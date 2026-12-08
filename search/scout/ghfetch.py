import json, urllib.request, urllib.parse, time, sys, os
qs = ['"Written on the Wall"', 'WOWII', 'WrittenOnTheWallII', 'Graffiti', 'WOW-', 'GraphConjecture']
items = {}
for q in qs:
    for page in range(1, 11):
        url = 'https://api.github.com/search/issues?' + urllib.parse.urlencode({'q': 'repo:google-deepmind/formal-conjectures ' + q, 'per_page': 100, 'page': page})
        try:
            with urllib.request.urlopen(urllib.request.Request(url, headers={'User-Agent': 'x'})) as r:
                d = json.load(r)
        except Exception as e:
            print('ERR', q, page, e, file=sys.stderr); time.sleep(20); continue
        its = d.get('items', [])
        for it in its:
            items[it['number']] = {k: it.get(k) for k in ('number', 'title', 'body', 'state', 'created_at', 'html_url')} | {'pr': 'pull_request' in it}
        print(q, page, d.get('total_count'), len(its), file=sys.stderr)
        time.sleep(7)
        if len(its) < 100: break
json.dump(items, open('gh/all_items.json', 'w'))
print(len(items))
