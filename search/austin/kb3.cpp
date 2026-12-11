// Small unfailing Knuth-Bendix completion prover for unit equalities over binary ops '*', '\\', '/'.
// (kb3: multi-operator version of kb.cpp; also stops when it derives X = t with X not in t.)
// Input file format (one per line):
//   axiom  <lhs> = <rhs>        terms use '*' (left-assoc not assumed; use parentheses), vars X Y Z W V U1.. (uppercase), constants lowercase
//   goal   <lhs> = <rhs>        ground (constants only; skolemize yourself)
// Output: proof as list of derived equations with parents.
#include <bits/stdc++.h>
using namespace std;

struct Node { int f, l, r; };            // f==0: binary '*', f>=BINB: binary '\\' (BINB+1) or '/' (BINB+2), 0<f<BINB: constant id, f<0: variable index (-1-v)
static const int BINB = 1 << 28;
inline bool BIN(int f) { return f == 0 || f >= BINB; }
inline bool CON(int f) { return f > 0 && f < BINB; }
static const char *OPC[3] = {"*", "\\", "/"};
inline const char *opname(int f) { return f == 0 ? OPC[0] : OPC[f - BINB]; }
static vector<Node> NODES;
static vector<int> W;                     // weight
static unordered_map<unsigned long long, int> HC;
static vector<string> CNAME = {"*"};
static map<string,int> CID;

static inline unsigned long long key(int f, int l, int r) {
    return ((unsigned long long)(unsigned)(f + 1000000) << 42) ^ ((unsigned long long)(unsigned)l << 21) ^ (unsigned long long)(unsigned)r;
}
int mk(int f, int l, int r) {
    unsigned long long k = ((unsigned long long)(unsigned)(f + 1000) * 1000003ULL) ^ ((unsigned long long)l << 32) ^ (unsigned long long)(unsigned)r * 2654435761ULL;
    // use exact key via pair map fallback
    static unordered_map<unsigned long long, vector<int>> H;
    auto &bucket = H[k];
    for (int id : bucket) { Node n = NODES[id]; if (n.f == f && n.l == l && n.r == r) return id; }
    int id = NODES.size();
    NODES.push_back({f, l, r});
    W.push_back(BIN(f) ? 1 + W[l] + W[r] : 1);
    bucket.push_back(id);
    return id;
}
int mkvar(int v) { return mk(-1 - v, -1, -1); }
int mkconst(const string &s) {
    auto it = CID.find(s);
    int c;
    if (it == CID.end()) { c = CNAME.size(); CNAME.push_back(s); CID[s] = c; } else c = it->second;
    return mk(c, -1, -1);
}
int mul(int a, int b) { return mk(0, a, b); }
inline bool isvar(int t) { return NODES[t].f < 0; }
inline int varof(int t) { return -1 - NODES[t].f; }

string show(int t) {
    Node n = NODES[t];
    if (n.f < 0) { int v = -1 - n.f; string s = "X"; s += to_string(v); return s; }
    if (CON(n.f)) return CNAME[n.f];
    return "(" + show(n.l) + opname(n.f) + show(n.r) + ")";
}

// ---------- parsing ----------
struct Parser {
    string s; size_t i = 0; map<string,int> vars;
    void ws() { while (i < s.size() && isspace((unsigned char)s[i])) i++; }
    int atom() {
        ws();
        if (s[i] == '(') { i++; int t = expr(); ws(); if (s[i] != ')') throw runtime_error("expected )"); i++; return t; }
        size_t j = i; while (j < s.size() && (isalnum((unsigned char)s[j]) || s[j] == '_')) j++;
        string name = s.substr(i, j - i); i = j;
        if (name.empty()) throw runtime_error("bad atom at " + to_string(i) + " in " + s);
        if (isupper((unsigned char)name[0])) {
            auto it = vars.find(name); int v;
            if (it == vars.end()) { v = vars.size(); vars[name] = v; } else v = it->second;
            return mkvar(v);
        }
        return mkconst(name);
    }
    int expr() { // left-assoc products
        int t = atom();
        while (true) { ws(); if (i < s.size() && (s[i] == '*' || s[i] == '\\' || s[i] == '/')) { int f = s[i] == '*' ? 0 : (s[i] == '\\' ? BINB + 1 : BINB + 2); i++; int u = atom(); t = mk(f, t, u); } else break; }
        return t;
    }
};

// ---------- substitution / matching / unification ----------
struct Subst {
    vector<pair<int,int>> b; // small assoc list var -> term
    int get(int v) const { for (auto &p : b) if (p.first == v) return p.second; return -1; }
    void set(int v, int t) { for (auto &p : b) if (p.first == v) { p.second = t; return; } b.push_back({v, t}); }
};
bool match(int p, int t, Subst &s) { // p pattern with vars, t term (vars in t treated as constants)
    Node np = NODES[p];
    if (np.f < 0) {
        int v = -1 - np.f; int cur = s.get(v);
        if (cur < 0) { s.set(v, t); return true; }
        return cur == t;
    }
    Node nt = NODES[t];
    if (np.f != nt.f) return false;
    if (CON(np.f)) return true;
    return match(np.l, nt.l, s) && match(np.r, nt.r, s);
}
int sapply(int t, const Subst &s) {
    Node n = NODES[t];
    if (n.f < 0) { int v = -1 - n.f; int b = s.get(v); return b < 0 ? t : sapply(b, s); }
    if (CON(n.f)) return t;
    int a = sapply(n.l, s), c = sapply(n.r, s);
    if (a == n.l && c == n.r) return t;
    return mk(n.f, a, c);
}
int inst(int t, const Subst &s) { // one-shot instantiation (for matching substitutions)
    Node n = NODES[t];
    if (n.f < 0) { int v = -1 - n.f; int b = s.get(v); return b < 0 ? t : b; }
    if (CON(n.f)) return t;
    int a = inst(n.l, s), c = inst(n.r, s);
    if (a == n.l && c == n.r) return t;
    return mk(n.f, a, c);
}
int walk(int t, const Subst &s) {
    while (isvar(t)) { int b = s.get(varof(t)); if (b < 0) return t; t = b; }
    return t;
}
bool occurs(int v, int t, const Subst &s) {
    t = walk(t, s);
    if (isvar(t)) return varof(t) == v;
    Node n = NODES[t];
    if (CON(n.f)) return false;
    return occurs(v, n.l, s) || occurs(v, n.r, s);
}
bool unify(int a, int b, Subst &s) {
    a = walk(a, s); b = walk(b, s);
    if (a == b) return true;
    if (isvar(a)) { if (occurs(varof(a), b, s)) return false; s.set(varof(a), b); return true; }
    if (isvar(b)) { if (occurs(varof(b), a, s)) return false; s.set(varof(b), a); return true; }
    Node na = NODES[a], nb = NODES[b];
    if (na.f != nb.f) return false;
    if (CON(na.f)) return true;
    return unify(na.l, nb.l, s) && unify(na.r, nb.r, s);
}
int shiftvars(int t, int off) {
    Node n = NODES[t];
    if (n.f < 0) return mkvar(varof(t) + off);
    if (CON(n.f)) return t;
    return mk(n.f, shiftvars(n.l, off), shiftvars(n.r, off));
}
void collectvars(int t, vector<int> &out) {
    Node n = NODES[t];
    if (n.f < 0) { int v = varof(t); if (find(out.begin(), out.end(), v) == out.end()) out.push_back(v); return; }
    if (CON(n.f)) return;
    collectvars(n.l, out); collectvars(n.r, out);
}
// rename vars of pair to 0..k-1 in order of first occurrence
pair<int,int> normvars(int l, int r) {
    vector<int> vs; collectvars(l, vs); collectvars(r, vs);
    Subst s; for (size_t i = 0; i < vs.size(); i++) s.set(vs[i], mkvar(1000000 + i));
    int l2 = sapply(l, s), r2 = sapply(r, s);
    Subst s2; for (size_t i = 0; i < vs.size(); i++) s2.set(1000000 + i, mkvar(i));
    return {sapply(l2, s2), sapply(r2, s2)};
}

// ---------- KBO ----------
void varcount(int t, map<int,int> &m, int sign) {
    Node n = NODES[t];
    if (n.f < 0) { m[varof(t)] += sign; return; }
    if (CON(n.f)) return;
    varcount(n.l, m, sign); varcount(n.r, m, sign);
}
static vector<int> PREC; // precedence for constants: higher = bigger; '*' biggest
int prec(int f) { if (f == 0) return 1 << 30; if (f >= BINB) return (1 << 30) + (f - BINB) * (getenv("DIVLOW") ? -2 : 1); return PREC[f]; }
bool kbo_gt(int s, int t);
bool kbo_gt_nv(int s, int t) { // var condition already checked
    if (s == t) return false;
    if (isvar(s)) return false;
    if (isvar(t)) return true; // t var occurring in s (var cond) and s != t
    int ws = W[s], wt = W[t];
    if (ws != wt) return ws > wt;
    Node a = NODES[s], b = NODES[t];
    if (a.f != b.f) return prec(a.f) > prec(b.f);
    if (CON(a.f)) return false;
    if (a.l != b.l) return kbo_gt(a.l, b.l);
    return kbo_gt(a.r, b.r);
}
bool kbo_gt(int s, int t) {
    if (s == t) return false;
    if (W[s] < W[t]) return false;
    map<int,int> m; varcount(s, m, 1); varcount(t, m, -1);
    for (auto &kv : m) if (kv.second < 0) return false;
    return kbo_gt_nv(s, t);
}

// ---------- equations ----------
struct Eq {
    int l, r;          // if oriented: l > r
    int oriented;      // 1: rule l->r ; 0: unorientable equation
    bool alive;
    vector<int> parents;
    string how;
    int kind = 0; // 0 axiom, 1 cp, 2 resimplified
    int axidx = -1;
};
static vector<Eq> EQS;
static vector<int> ACTIVE;   // ids of active equations
static long long GEN = 0;

// rewriting: try rewrite at root of t with an active eq; returns new term or -1
// index by root symbol of lhs (both directions for unorientable)
struct RuleRef { int eq; int dir; }; // dir 0: l->r, 1: r->l
// fixed-depth discrimination trie over slots: root, l, r, ll, lr, rl, rr
// codes: 0='*', c>0 const, -1 = var (wildcard in pattern), -2 = absent
struct TNode { unordered_map<int,int> ch; vector<RuleRef> rules; };
static vector<TNode> TRIE(1);
void slots(int t, int out[7]) {
    for (int i = 0; i < 7; i++) out[i] = -2;
    auto code = [&](int x) { int f = NODES[x].f; return f < 0 ? -1 : f; };
    out[0] = code(t);
    if (!BIN(NODES[t].f)) return;
    int l = NODES[t].l, r = NODES[t].r;
    out[1] = code(l); out[2] = code(r);
    if (BIN(NODES[l].f)) { out[3] = code(NODES[l].l); out[4] = code(NODES[l].r); }
    if (BIN(NODES[r].f)) { out[5] = code(NODES[r].l); out[6] = code(NODES[r].r); }
}
void index_add(int e) {
    Eq &q = EQS[e];
    auto add = [&](int lhs, int dir) {
        if (NODES[lhs].f < 0) return;
        int sl[7]; slots(lhs, sl);
        int node = 0;
        for (int i = 0; i < 7; i++) {
            auto it = TRIE[node].ch.find(sl[i]);
            if (it == TRIE[node].ch.end()) { TRIE.push_back(TNode()); int nn = TRIE.size() - 1; TRIE[node].ch[sl[i]] = nn; node = nn; }
            else node = it->second;
        }
        TRIE[node].rules.push_back({e, dir});
    };
    add(q.l, 0);
    if (!q.oriented) add(q.r, 1);
}
static vector<int> *USED = nullptr;
static int TSL[7];
int try_rules(int t, const vector<RuleRef> &rs) {
    for (auto &rr : rs) {
        Eq &q = EQS[rr.eq];
        if (!q.alive) continue;
        int lhs = rr.dir == 0 ? q.l : q.r, rhs = rr.dir == 0 ? q.r : q.l;
        Subst s;
        if (!match(lhs, t, s)) continue;
        int res = inst(rhs, s);
        if (!q.oriented) {
            vector<int> vl, vr; collectvars(lhs, vl); collectvars(rhs, vr);
            bool extra = false; for (int v : vr) if (find(vl.begin(), vl.end(), v) == vl.end()) extra = true;
            if (extra) continue;
            if (!kbo_gt(t, res)) continue;
        }
        if (USED) USED->push_back(rr.eq);
        return res;
    }
    return -1;
}
int trie_search(int node, int i, int t) {
    if (i == 7) return try_rules(t, TRIE[node].rules);
    int c = TSL[i];
    auto &ch = TRIE[node].ch;
    if (c == -2) { auto it = ch.find(-2); if (it != ch.end()) return trie_search(it->second, i + 1, t); return -1; }
    auto it = ch.find(c);
    if (it != ch.end()) { int r = trie_search(it->second, i + 1, t); if (r >= 0) return r; }
    if (c != -1) {
        // pattern var at slot i: then pattern's sub-slots under i are absent
        auto it2 = ch.find(-1);
        if (it2 != ch.end()) {
            // skip children slots of i (they are -2 in pattern); emulate by temporarily marking them absent
            int saved[7]; memcpy(saved, TSL, sizeof TSL);
            if (i == 1) { TSL[3] = TSL[4] = -2; }
            if (i == 2) { TSL[5] = TSL[6] = -2; }
            int r = trie_search(it2->second, i + 1, t);
            memcpy(TSL, saved, sizeof TSL);
            if (r >= 0) return r;
        }
    }
    return -1;
}
int rewrite_root(int t) {
    slots(t, TSL);
    return trie_search(0, 0, t);
}
struct NFE { long long gen; int res; int uid; };
static unordered_map<int, NFE> NF;
static vector<vector<int>> UPOOL;
int normalize_rec(int t, vector<int> &used) {
    auto it = NF.find(t);
    vector<int> my;
    int cur = t;
    if (it != NF.end()) {
        NFE e = it->second;
        if (e.uid >= 0) my = UPOOL[e.uid];
        cur = e.res;
        if (e.gen == GEN) { used.insert(used.end(), my.begin(), my.end()); return cur; }
    }
    while (true) {
        Node n = NODES[cur];
        if (BIN(n.f)) {
            int a = normalize_rec(n.l, my), b = normalize_rec(n.r, my);
            if (a != n.l || b != n.r) cur = mk(n.f, a, b);
        }
        vector<int> one; USED = &one;
        int r = rewrite_root(cur);
        USED = nullptr;
        if (r < 0) break;
        my.push_back(one[0]);
        cur = r;
    }
    sort(my.begin(), my.end()); my.erase(unique(my.begin(), my.end()), my.end());
    int uid = -1;
    if (!my.empty()) { UPOOL.push_back(my); uid = UPOOL.size() - 1; }
    NF[t] = {GEN, cur, uid};
    used.insert(used.end(), my.begin(), my.end());
    return cur;
}
int normalize(int t) {
    if (NF.size() > 6000000) { NF.clear(); UPOOL.clear(); }
    vector<int> used;
    int r = normalize_rec(t, used);
    if (USED) USED->insert(USED->end(), used.begin(), used.end());
    return r;
}

// ---------- passive queue ----------
struct Cand { int w; long long age; int l, r; int p1, p2; int kind; };
struct CandCmp { bool operator()(const Cand &a, const Cand &b) const { if (a.w != b.w) return a.w > b.w; return a.age > b.age; } };
static priority_queue<Cand, vector<Cand>, CandCmp> PASSIVE;
static long long AGE = 0;
static int MAXW = 40;
static long long DISCARDED = 0;

static int PUSHKIND = 1;
void push_cand(int l, int r, int p1, int p2) {
    if (l == r) return;
    int w = W[l] + W[r];
    if (W[l] > MAXW || W[r] > MAXW) { DISCARDED++; return; }
    PASSIVE.push({w, AGE++, l, r, p1, p2, PUSHKIND});
}

// subterm positions enumeration
void subterms(int t, vector<pair<int,vector<char>>> &out, vector<char> &path) {
    Node n = NODES[t];
    if (n.f < 0) return;
    out.push_back({t, path});
    if (CON(n.f)) return;
    path.push_back(0); subterms(n.l, out, path); path.pop_back();
    path.push_back(1); subterms(n.r, out, path); path.pop_back();
}
int replace_at(int t, const vector<char> &path, size_t i, int repl) {
    if (i == path.size()) return repl;
    Node n = NODES[t];
    if (path[i] == 0) return mk(n.f, replace_at(n.l, path, i + 1, repl), n.r);
    return mk(n.f, n.l, replace_at(n.r, path, i + 1, repl));
}

// critical pairs of "into" rule (l1->r1) with "from" rule (l2->r2): overlap l2 onto non-var subterm of l1
void cps(int e1, int dir1, int e2, int dir2) {
    Eq &a = EQS[e1], &b = EQS[e2];
    int l1 = dir1 == 0 ? a.l : a.r, r1 = dir1 == 0 ? a.r : a.l;
    int l2 = dir2 == 0 ? b.l : b.r, r2 = dir2 == 0 ? b.r : b.l;
    if (isvar(l1)) return;
    int L2 = shiftvars(l2, 500), R2 = shiftvars(r2, 500);
    vector<pair<int,vector<char>>> subs; vector<char> path;
    subterms(l1, subs, path);
    for (auto &sp : subs) {
        if (isvar(sp.first)) continue;
        if (e1 == e2 && dir1 == dir2 && sp.second.empty()) continue; // trivial self overlap at root
        Subst s;
        if (!unify(sp.first, L2, s)) continue;
        int l1s = sapply(l1, s), r1s = sapply(r1, s), r2s = sapply(R2, s);
        if (!a.oriented && kbo_gt(r1s, l1s)) continue;
        if (!b.oriented && kbo_gt(r2s, sapply(L2, s))) continue;
        int lhs = replace_at(l1s, sp.second, 0, r2s);
        auto pr = normvars(lhs, r1s);
        push_cand(pr.first, pr.second, e1, e2);
    }
}

int add_eq(int l, int r, vector<int> parents, string how) {
    Eq q; q.alive = true; q.parents = parents; q.how = how;
    if (kbo_gt(l, r)) { q.l = l; q.r = r; q.oriented = 1; }
    else if (kbo_gt(r, l)) { q.l = r; q.r = l; q.oriented = 1; }
    else { q.l = l; q.r = r; q.oriented = 0; }
    EQS.push_back(q);
    return EQS.size() - 1;
}


// ---------------- proof reconstruction & Lean export ----------------
struct Inst { int eq; vector<int> args; };
int nvars_of(int e) { vector<int> vs; collectvars(EQS[e].l, vs); collectvars(EQS[e].r, vs); int m = 0; for (int v : vs) m = max(m, v + 1); return m; }
static int FILLER = -1;
int rnorm(int t, const vector<int> &rules, vector<Inst> &rec, int depth = 0) {
    if (depth > 100000) return t;
    int cur = t;
    while (true) {
        Node n = NODES[cur];
        if (BIN(n.f)) {
            int a = rnorm(n.l, rules, rec, depth + 1), b = rnorm(n.r, rules, rec, depth + 1);
            if (a != n.l || b != n.r) cur = mk(n.f, a, b);
        }
        bool done = false;
        for (int e : rules) {
            Eq &q = EQS[e];
            for (int dir = 0; dir < (q.oriented ? 1 : 2) && !done; dir++) {
                int lhs = dir == 0 ? q.l : q.r, rhs = dir == 0 ? q.r : q.l;
                if (isvar(lhs)) continue;
                Subst sb;
                if (!match(lhs, cur, sb)) continue;
                vector<int> vl, vr; collectvars(lhs, vl); collectvars(rhs, vr);
                bool extra = false; for (int v : vr) if (find(vl.begin(), vl.end(), v) == vl.end()) extra = true;
                if (extra) continue;
                int res = inst(rhs, sb);
                if (!q.oriented && !kbo_gt(cur, res)) continue;
                Inst in; in.eq = e; int m = nvars_of(e);
                for (int i = 0; i < m; i++) { int b = sb.get(i); in.args.push_back(b < 0 ? FILLER : b); }
                rec.push_back(in);
                cur = res; done = true;
            }
            if (done) break;
        }
        if (!done) break;
    }
    return cur;
}
// rename: map vars of (A,B) in first-occurrence order to 0..; others -> FILLER
int renameT(int t, const map<int,int> &rho) {
    Node n = NODES[t];
    if (n.f < 0) { auto it = rho.find(varof(t)); return it == rho.end() ? FILLER : mkvar(it->second); }
    if (CON(n.f)) return t;
    return mk(n.f, renameT(n.l, rho), renameT(n.r, rho));
}
static set<int> SKOLEMS;
static vector<string> AXNAME;
static string PFX = "";
static vector<int> SKORDER;
string leanT(int t) {
    Node n = NODES[t];
    if (n.f < 0) return "x" + to_string(varof(t));
    if (CON(n.f)) { if (SKOLEMS.count(n.f)) return CNAME[n.f]; return "(Th.c_" + CNAME[n.f] + " : G)"; }
    return "(" + leanT(n.l) + " " + opname(n.f) + " " + leanT(n.r) + ")";
}
string binders(int m) { if (m == 0) return ""; string s = " ("; for (int i = 0; i < m; i++) s += (i ? " x" : "x") + to_string(i); return s + " : G)"; }
bool try_finish(int E, int A, int B, vector<Inst> insts, const vector<int> &rules, string &out) {
    vector<Inst> rec;
    int A2 = rnorm(A, rules, rec), B2 = rnorm(B, rules, rec);
    vector<int> vs; collectvars(A2, vs); collectvars(B2, vs);
    map<int,int> rho; for (size_t i = 0; i < vs.size(); i++) rho[vs[i]] = i;
    int a3 = renameT(A2, rho), b3 = renameT(B2, rho);
    Eq &q = EQS[E];
    if (!((a3 == q.l && b3 == q.r) || (a3 == q.r && b3 == q.l))) return false;
    for (auto &r : rec) insts.push_back(r);
    stringstream ss;
    ss << "theorem " << PFX << "E" << E << binders(nvars_of(E)) << " : " << leanT(q.l) << " = " << leanT(q.r) << " := by\n";
    int k = 0;
    for (auto &in : insts) {
        if (in.eq <= -1000) { int ai = -1000 - in.eq; if (AXNAME[ai].empty()) ss << "  have i" << k++ << " := Th.ax" << ai; else ss << "  have i" << k++ << " := " << AXNAME[ai] << " (G := G)"; }
        else ss << "  have i" << k++ << " := " << PFX << "E" << in.eq << " (G := G)";
        for (int a : in.args) ss << " " << leanT(renameT(a, rho));
        ss << "\n";
    }
    ss << "  grind\n\n";
    out = ss.str();
    return true;
}
string reconstruct(int E) {
    Eq &q = EQS[E];
    string out;
    vector<int> rules(q.parents.begin() + (q.kind == 0 ? 1 : 2), q.parents.end());
    sort(rules.begin(), rules.end()); rules.erase(unique(rules.begin(), rules.end()), rules.end());
    if (q.kind == 0) {
        // axiom (possibly simplified): raw = axiom eq
        int ax = q.axidx; Eq &A = EQS[ax];
        Inst in; in.eq = -1000 - ax; int m = nvars_of(ax); for (int i = 0; i < m; i++) in.args.push_back(mkvar(i));
        if (try_finish(E, A.l, A.r, {in}, rules, out)) return out;
        return "-- FAILED axiom E" + to_string(E) + "\n";
    }
    int p1 = q.parents[0], p2 = q.parents[1];
    if (q.kind == 2) {
        Inst in; in.eq = p1; int m = nvars_of(p1); for (int i = 0; i < m; i++) in.args.push_back(mkvar(i));
        if (try_finish(E, EQS[p1].l, EQS[p1].r, {in}, rules, out)) return out;
        return "-- FAILED resimp E" + to_string(E) + "\n";
    }
    for (int d1 = 0; d1 < (EQS[p1].oriented ? 1 : 2); d1++) for (int d2 = 0; d2 < (EQS[p2].oriented ? 1 : 2); d2++) {
        Eq &a = EQS[p1], &b = EQS[p2];
        int l1 = d1 == 0 ? a.l : a.r, r1 = d1 == 0 ? a.r : a.l;
        int l2 = d2 == 0 ? b.l : b.r, r2 = d2 == 0 ? b.r : b.l;
        if (isvar(l1)) continue;
        int L2 = shiftvars(l2, 500), R2 = shiftvars(r2, 500);
        vector<pair<int,vector<char>>> subs; vector<char> path; subterms(l1, subs, path);
        for (auto &sp : subs) {
            if (isvar(sp.first)) continue;
            Subst sb;
            if (!unify(sp.first, L2, sb)) continue;
            int l1s = sapply(l1, sb), r1s = sapply(r1, sb), r2s = sapply(R2, sb);
            int lhs = replace_at(l1s, sp.second, 0, r2s);
            Inst i1; i1.eq = p1; for (int i = 0; i < nvars_of(p1); i++) i1.args.push_back(sapply(mkvar(i), sb));
            Inst i2; i2.eq = p2; for (int i = 0; i < nvars_of(p2); i++) i2.args.push_back(sapply(mkvar(500 + i), sb));
            if (try_finish(E, lhs, r1s, {i1, i2}, rules, out)) return out;
        }
    }
    return "-- FAILED cp E" + to_string(E) + "\n";
}

int main(int argc, char **argv) {
    if (argc < 2) { fprintf(stderr, "usage: kb file [maxw] [maxsteps]\n"); return 1; }
    if (argc > 2) MAXW = atoi(argv[2]);
    long long MAXSTEPS = argc > 3 ? atoll(argv[3]) : 200000;
    ifstream in(argv[1]);
    string line;
    vector<pair<int,int>> axioms; vector<pair<int,int>> goals;
    vector<string> precorder;
    while (getline(in, line)) {
        if (line.empty() || line[0] == '#') continue;
        stringstream ss(line); string kind; ss >> kind;
        string rest; getline(ss, rest);
        if (kind == "prec") { stringstream ps(rest); string c; while (ps >> c) precorder.push_back(c); continue; }
        size_t eqp = rest.find('=');
        Parser p1; p1.s = rest.substr(0, eqp); int l = p1.expr();
        Parser p2; p2.s = rest.substr(eqp + 1); p2.vars = p1.vars; int r = p2.expr();
        if (kind == "axiom") { axioms.push_back(normvars(l, r)); AXNAME.push_back(""); }
        else if (kind.rfind("lemma:", 0) == 0) { axioms.push_back(normvars(l, r)); AXNAME.push_back(kind.substr(6)); }
        else goals.push_back({l, r});
    }
    PREC.assign(CNAME.size() + 8, 0);
    for (size_t i = 1; i < CNAME.size(); i++) PREC[i] = 0;
    for (size_t i = 0; i < precorder.size(); i++) { auto it = CID.find(precorder[i]); if (it != CID.end()) PREC[it->second] = 1000 - i; }
    for (auto &a : axioms) { int e = add_eq(a.first, a.second, {}, "axiom"); push_cand(EQS[e].l, EQS[e].r, -1 - e, -1); EQS[e].alive = false; }
    // (axioms enter via passive with marker parents)
    long long steps = 0;
    vector<int> goalused;
    auto check_goal = [&]() -> bool {
        for (auto &g : goals) {
            vector<int> used; vector<int>*sv=&used;
            USED = nullptr; int a, b; { vector<int> u1; a = normalize_rec(g.first, u1); vector<int> u2; b = normalize_rec(g.second, u2); used.insert(used.end(),u1.begin(),u1.end()); used.insert(used.end(),u2.begin(),u2.end()); }
            if (a != b) return false;
            goalused.insert(goalused.end(), used.begin(), used.end());
        }
        return true;
    };
    while (!PASSIVE.empty() && steps < MAXSTEPS) {
        Cand c = PASSIVE.top(); PASSIVE.pop();
        if (getenv("TRACE")) fprintf(stderr, " pop w=%d passive=%zu %s = %s\n", c.w, PASSIVE.size(), show(c.l).c_str(), show(c.r).c_str());
        vector<int> used;
        int l = normalize_rec(c.l, used), r = normalize_rec(c.r, used);
        if (NF.size() > 6000000) { NF.clear(); UPOOL.clear(); }
        if (l == r) continue;
        auto pr = normvars(l, r); l = pr.first; r = pr.second;
        vector<int> parents;
        if (c.p1 < 0) parents.push_back(c.p1); // axiom marker
        else { parents.push_back(c.p1); parents.push_back(c.p2); }
        for (int u : used) parents.push_back(u);
        int e = add_eq(l, r, parents, c.p1 < 0 ? "axiom" : (c.kind == 2 ? "resimp" : "cp"));
        EQS[e].kind = c.p1 < 0 ? 0 : c.kind;
        if (c.p1 < 0) EQS[e].axidx = -1 - c.p1;
        steps++;
        GEN++;
        {
            Eq &tq = EQS[e];
            auto triv = [&](int a, int b) { if (!isvar(a)) return false; vector<int> vs; collectvars(b, vs); return find(vs.begin(), vs.end(), varof(a)) == vs.end(); };
            if (triv(tq.l, tq.r) || triv(tq.r, tq.l)) {
                printf("TRIVIAL after %lld steps: E%d %s = %s\n", steps, e, show(tq.l).c_str(), show(tq.r).c_str());
                set<int> need; vector<int> st = {e};
                while (!st.empty()) { int x = st.back(); st.pop_back(); if (x < 0) continue; if (need.count(x)) continue; need.insert(x); for (int p : EQS[x].parents) if (p >= 0) st.push_back(p); }
                for (int x : need) {
                    printf("E%d: %s = %s   [%s", x, show(EQS[x].l).c_str(), show(EQS[x].r).c_str(), EQS[x].how.c_str());
                    for (int p : EQS[x].parents) { if (p >= 0) printf(" E%d", p); else printf(" ax%d", -1 - p); }
                    printf("]\n");
                }
                return 0;
            }
        }
        if (getenv("TRACE")) fprintf(stderr, "act E%d %s %s %s\n", e, show(EQS[e].l).c_str(), EQS[e].oriented?"->":"=", show(EQS[e].r).c_str());
        // interreduce: remove actives whose lhs reducible by new eq
        ACTIVE.push_back(e);
        index_add(e);
        vector<int> keep;
        for (int a : ACTIVE) {
            if (a == e) { keep.push_back(a); continue; }
            Eq &q = EQS[a];
            // check if lhs reducible by e alone
            Subst s; bool red = false;
            vector<pair<int,vector<char>>> subs; vector<char> path; subterms(q.l, subs, path);
            Eq &ne = EQS[e];
            for (auto &sp : subs) {
                Subst s1;
                if (match(ne.l, sp.first, s1)) {
                    if (ne.oriented) { red = true; break; }
                    int res = inst(ne.r, s1);
                    if (kbo_gt(sp.first, res)) { red = true; break; }
                }
                if (!ne.oriented) {
                    Subst s2;
                    if (match(ne.r, sp.first, s2)) { int res = inst(ne.l, s2); if (kbo_gt(sp.first, res)) { red = true; break; } }
                }
            }
            if (red && !(q.parents.size() == 1 && q.parents[0] < 0 && false)) {
                q.alive = false;
                NF.clear(); UPOOL.clear();   // cached normal forms may rely on the retired rule
                PUSHKIND = 2; push_cand(q.l, q.r, a, a); PUSHKIND = 1; // re-enter for re-simplification
            } else keep.push_back(a);
        }
        ACTIVE.swap(keep);
        if (getenv("TRACE")) fprintf(stderr, " interreduced, active %zu\n", ACTIVE.size());
        // generate critical pairs between e and all actives
        for (int a : ACTIVE) {
            int da = EQS[a].oriented ? 1 : 2, de = EQS[e].oriented ? 1 : 2;
            for (int x = 0; x < de; x++) for (int y = 0; y < da; y++) {
                cps(e, x, a, y);
                if (a != e) cps(a, y, e, x);
            }
        }
        if (steps % 500 == 0) {
            fprintf(stderr, "steps %lld active %zu passive %zu terms %zu\n", steps, ACTIVE.size(), PASSIVE.size(), NODES.size());
            if (NODES.size() > 30000000 || PASSIVE.size() > 20000000) { fprintf(stderr, "memory cap\n"); break; }
        }
        if (check_goal()) {
            printf("PROOF FOUND after %lld steps\n", steps);
            // print ancestors
            set<int> need; vector<int> st(goalused.begin(), goalused.end());
            while (!st.empty()) { int x = st.back(); st.pop_back(); if (x < 0) continue; if (need.count(x)) continue; need.insert(x); for (int p : EQS[x].parents) if (p >= 0) st.push_back(p); }
            for (int x : need) {
                printf("E%d: %s = %s   [%s", x, show(EQS[x].l).c_str(), show(EQS[x].r).c_str(), EQS[x].how.c_str());
                for (int p : EQS[x].parents) { if (p >= 0) printf(" E%d", p); else printf(" ax%d", -1 - p); }
                printf("]\n");
            }
            printf("GOAL uses:"); for (int u : goalused) printf(" E%d", u); printf("\n");
            if (getenv("LEANOUT")) {
                // skolems: constants in goals not in axioms
                set<int> axc;
                function<void(int,set<int>&)> consts = [&](int t, set<int> &o) { Node n = NODES[t]; if (CON(n.f)) o.insert(n.f); else if (BIN(n.f)) { consts(n.l, o); consts(n.r, o); } };
                for (size_t i = 0; i < axioms.size(); i++) { consts(EQS[i].l, axc); consts(EQS[i].r, axc); }
                set<int> gc; for (auto &g : goals) { consts(g.first, gc); consts(g.second, gc); }
                for (int c : gc) if (!axc.count(c)) SKOLEMS.insert(c);
                if (!axc.empty()) FILLER = mk(*axc.begin(), -1, -1); else FILLER = mkvar(0);
                ofstream lo(getenv("LEANOUT"));
                if (getenv("LEANPREFIX")) PFX = getenv("LEANPREFIX");
                bool hdr = getenv("LEANHEADER") != nullptr;
                if (hdr) lo << "import Mathlib\n\nnamespace KBProof\n\nclass Th (G : Type*) extends Mul G where\n";
                if (hdr) for (int c : axc) lo << "  c_" << CNAME[c] << " : G\n";
                for (size_t i = 0; i < axioms.size() && hdr; i++) {
                    if (!AXNAME[i].empty()) continue;
                    int m = nvars_of(i);
                    lo << "  ax" << i << " : ∀";
                    if (m == 0) lo << " _u : Unit,"; else { for (int j = 0; j < m; j++) lo << " x" << j; lo << " : G,"; }
                    // print with G-typed constants: need Th fields; inside class use field names directly
                    string L = leanT(EQS[i].l), R = leanT(EQS[i].r);
                    auto fix = [&](string t) { for (int c : axc) { string a = "(Th.c_" + CNAME[c] + " : G)", b = "c_" + CNAME[c]; size_t pos; while ((pos = t.find(a)) != string::npos) t.replace(pos, a.size(), b); } return t; };
                    lo << " " << fix(L) << " = " << fix(R) << "\n";
                }
                if (hdr) lo << "\nvariable {G : Type*} [Th G]\n\nset_option maxHeartbeats 2000000\n\n";
                for (int x : need) lo << reconstruct(x);
                // goal
                for (auto &g : goals) {
                    vector<int> rules(goalused.begin(), goalused.end());
                    sort(rules.begin(), rules.end()); rules.erase(unique(rules.begin(), rules.end()), rules.end());
                    vector<Inst> rec;
                    int A2 = rnorm(g.first, rules, rec), B2 = rnorm(g.second, rules, rec);
                    lo << "theorem " << (PFX.empty() ? string("goal") : PFX.substr(0, PFX.size() - 1));
                    { vector<int> ord; function<void(int)> occ = [&](int t) { Node n = NODES[t]; if (n.f > 0 && SKOLEMS.count(n.f) && find(ord.begin(), ord.end(), n.f) == ord.end()) ord.push_back(n.f); else if (BIN(n.f)) { occ(n.l); occ(n.r); } }; occ(g.first); occ(g.second);
                      for (int c : ord) lo << " (" << CNAME[c] << " : G)"; }
                    lo << " : " << leanT(g.first) << " = " << leanT(g.second) << " := by\n";
                    if (A2 != B2) lo << "  -- WARNING: restricted normalization did not join\n";
                    int k = 0;
                    map<int,int> idm;
                    for (auto &in : rec) { lo << "  have g" << k++ << " := " << PFX << "E" << in.eq << " (G := G)"; for (int a : in.args) lo << " " << leanT(a); lo << "\n"; }
                    lo << "  grind\n\n";
                }
                if (hdr) lo << "end KBProof\n";
            }
            return 0;
        }
    }
    printf("NO PROOF (steps %lld, passive %zu, discarded %lld, active %zu)\n", steps, PASSIVE.size(), DISCARDED, ACTIVE.size());
    // dump active rules for inspection
    if (getenv("DUMP")) for (int a : ACTIVE) printf("A%d: %s %s %s\n", a, show(EQS[a].l).c_str(), EQS[a].oriented ? "->" : "=", show(EQS[a].r).c_str());
    return 0;
}
