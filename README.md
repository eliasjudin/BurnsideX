# BurnsideX

A Lean 4 formalization showing that the free Burnside group on at least two
generators is infinite for every odd exponent at least 491. It lowers the bound
of 557 in Atkarskaya, Rips and Tent’s
[*The Burnside problem for odd exponents*](https://arxiv.org/abs/2303.15997).

```lean
theorem BurnsideX.freeBurnside_infinite (m n : ℕ) (hm : 2 ≤ m)
    (hn : Odd n) (hbound : 491 ≤ n) :
    Infinite (PresentedGroup (Set.range fun w : FreeGroup (Fin m) => w ^ n))
```

By [Elias Judin](https://github.com/eliasjudin) and
[Stefano Rocca](https://github.com/ster-oc). See
[`formalization.yaml`](formalization.yaml) for sources and contributions.

## Citation

If you use this formalization, please cite:

E. Judin and S. Rocca, [*Free Burnside groups of odd exponent: from 557 to 491*](https://arxiv.org/abs/2611.40101v1), arXiv:2611.40101v1 (2026).

See [`CITATION.cff`](CITATION.cff). The paper cites [proof revision `884ca9e`](https://github.com/eliasjudin/BurnsideX/commit/884ca9e678cb52047b6af8927bfd90dd3872b9ef).

## Build

The project pins Lean 4.36.0 and uses
[BurnsideART](https://github.com/ster-oc/BurnsideART).

```sh
lake exe cache get
lake build
lake env lean verification/Check.lean
```

Import `BurnsideX`. The theorem is in
[`BurnsideX/Infinitude.lean`](BurnsideX/Infinitude.lean).

## Comparator

On Linux with `bubblewrap` installed, run:

```sh
lake comparator --paranoid --config comparator.json
```

The independent statement is in
[`verification/Challenge.lean`](verification/Challenge.lean). Comparator permits
only `propext`, `Classical.choice` and `Quot.sound`.

## License

[Apache 2.0](LICENSE).
