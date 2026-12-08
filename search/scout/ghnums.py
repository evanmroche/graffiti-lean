import json, re
items = json.load(open('gh/all_items.json'))
from collections import defaultdict
touch = defaultdict(list)
for k, it in items.items():
    text = (it['title'] or '') + '\n' + (it['body'] or '')
    t = it['title'] or ''
    # numbers in title
    nums = set()
    for m in re.finditer(r'(?<![\d.#])(\d{1,3}[a-f]?)(?![\d.])', t):
        nums.add(m.group(1))
    for m in re.finditer(r'(\d{1,3})\s*-\s*(\d{1,3})', t):
        a, b = int(m.group(1)), int(m.group(2))
        if a < b and b - a < 30:
            for x in range(a, b + 1): nums.add(str(x))
    for m in re.finditer(r'[Cc]onjecture\s*(\d{1,3}[a-f]?)|GraphConjecture(\d{1,3}[a-f]?)|WOWII\s*#?(\d{1,3}[a-f]?)', text):
        nums.add(next(g for g in m.groups() if g))
    for n in nums:
        touch[n].append((it['number'], it['state'], 'PR' if it['pr'] else 'IS', it['created_at'][:10], t[:90]))
json.dump(touch, open('gh/touch.json', 'w'))
import sys
for n in sys.argv[1:]:
    print(n, touch.get(n))
