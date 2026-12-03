"""Exhaustive small-block check of marker routing and diagonal phase exponents."""
from itertools import product


def check(keys, alphabet):
    size = len(keys)
    records = [(key, 0) for key in keys] + [(key, 1) for key in range(alphabet)]
    width = 1 << (len(records) - 1).bit_length()
    records.extend([(alphabet, 2)] * (width - len(records)))
    swaps = []
    block = 2
    while block <= width:
        gap = block // 2
        while gap:
            for left in range(width):
                right = left ^ gap
                if right <= left:
                    continue
                ascending = (left & block) == 0
                swap = (records[left] > records[right] if ascending
                        else records[left] < records[right])
                if swap:
                    records[left], records[right] = records[right], records[left]
                    swaps.append((left, right))
            gap //= 2
        block *= 2
    assert records == sorted(records)
    counts = []
    total = 0
    for key, tag in records:
        total += tag == 0
        counts.append(total)
    for left, right in reversed(swaps):
        counts[left], counts[right] = counts[right], counts[left]
    cumulative = [0] + counts[size:size + alphabet]
    histogram = [b-a for a, b in zip(cumulative, cumulative[1:])]
    # Equality for each key checks the exponent of every independent phase.
    assert histogram == [keys.count(key) for key in range(alphabet)]


if __name__ == "__main__":
    cases = 0
    for size, alphabet in [(2, 2), (4, 2), (4, 4), (8, 2)]:
        for keys in product(range(alphabet), repeat=size):
            check(keys, alphabet)
            cases += 1
    print(cases, "basis inputs passed")
