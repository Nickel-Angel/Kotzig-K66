"""Independent Burnside counts for canonical change supports, through size 32."""
from collections import Counter
import json
from math import gcd


def norm(x, q):
    return min(x % q, (-x) % q)


def counts(repair):
    units = [1,16,61] if repair else [u for u in range(1,33) if gcd(u,65)==1]
    target = 1 if repair else 1023
    total = Counter()
    eligible = Counter()
    for u in units:
        seen = set()
        dp = Counter({(0,0): 1})
        for i in range(1, 33):
            if i in seen:
                continue
            x, n, mask = i, 0, 0
            while x not in seen:
                seen.add(x)
                n += 1
                if repair:
                    mask |= int(x in (13,26))
                else:
                    mask |= (1 << norm(x, 13)) | (1 << (7 + norm(x, 5)))
                x = norm(u*x, 65)
            # A fixed subset must include the whole cycle, or none of it.
            assert x == i
            extra = Counter()
            for (k, b), v in dp.items():
                extra[k+n, b|mask] += v
            dp.update(extra)
        for k in range(33):
            total[k] += dp[k, target]
            if u == 1:
                eligible[k] = dp[k, target]
    assert all(v % len(units) == 0 for v in total.values())
    return {k: dict(eligible=eligible[k], representatives=total[k]//len(units))
            for k in range(1, 33)}


if __name__ == "__main__":
    print(json.dumps(dict(pattern=counts(False), repair=counts(True)), indent=2))
