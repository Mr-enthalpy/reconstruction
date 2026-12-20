"""Scalar disk calculations only. Independent checks on the binary nodes."""
from mpmath import mp


def energy(r):
    m = ((1 - r) / (1 + r)) ** 2
    return mp.pi * mp.ellipk(m) / mp.ellipk(1 - m)


def distance(x, y):
    return abs((x - y) / (1 - x * y))


def nodes(k, r):
    if not k:
        return []
    # tanh(D/2) and the two inverse branches of the squared centered coordinate.
    s = mp.tanh(mp.atanh(r) / 2)
    assert abs(energy(s*s) - 2 * energy(r)) < mp.mpf('1e-60')
    out = [s] if k % 2 else []
    for y in nodes(k // 2, s*s):
        for z in (mp.sqrt(y), -mp.sqrt(y)):
            out.append((s + z) / (1 + s*z))
    return sorted(out)


def peak(r, roots):
    # In the rapidity coordinate log|tanh(x-y)| is strictly concave in each gap.
    u = list(map(mp.atanh, roots))
    candidates = [mp.zero, mp.atanh(r)]
    for left, right in zip(u, u[1:]):
        for _ in range(55):
            mid = (left + right) / 2
            if mp.fsum(1 / mp.sinh(2*(mid - a)) for a in u) > 0:
                left = mid
            else:
                right = mid
        candidates.append((left + right) / 2)
    return max(mp.fprod(distance(mp.tanh(x), y) for y in roots) for x in candidates)


if __name__ == "__main__":
    mp.dps = 160
    count = 0
    for r in map(mp.mpf, ("0.01", "0.25", "0.55", "0.95", "0.9999")):
        for k in (1, 2, 3, 4, 5, 7, 8, 11, 16):
            roots = nodes(k, r)
            assert len(roots) == k and len(set(roots)) == k
            assert 0 < min(roots) and max(roots) < r
            loss = peak(r, roots) * mp.exp(k * energy(r))
            assert 1 <= loss <= k + 1
            if k & (k - 1) == 0:
                assert loss <= 2
            count += 1
    print(f"{count} binary node checks including intervals close to the disk boundary")
