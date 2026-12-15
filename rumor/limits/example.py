"""Reproduce the unit-seed stress test, excluding the step that hits zero."""
def audit(n=69, width=10):
    x = 1
    first = {}
    block = 0
    for step in range(1, 12162):
        bit, x = divmod(2*x, n+step)
        assert bit in (0, 1)
        if x == 0:
            break
        block = (2*block+bit) % (1 << width)
        if step >= width:
            first.setdefault(block, step)
    assert x == 0 and step == 12161
    assert set(first) == set(range(1 << width))
    last = max(first, key=first.get)
    print(f'Start {n}, seed 1. Saw {len(first)} distinct {width}-bit patterns by step {first[last]}.')
    print(f'Last new word {last:0{width}b}. First zero at step {step}, absolute index {n+step}.')
if __name__ == "__main__":
    audit()
