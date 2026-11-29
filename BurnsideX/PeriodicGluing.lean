module

public import BurnsideX.Proof.Rank.NestingRationalGluing
public import BurnsideX.Proof.Rank.NestingPeriodicMarkers
public import BurnsideX.Proof.Semicanonical.SuccessfulScanTransport
public import BurnsideX.Proof.Rank.LongPeriodicTables
public import BurnsideX.Proof.Rank.FourteenActualLabels
public import BurnsideX.Proof.Rank.PeriodicGapFourteen
public import BurnsideX.Proof.Rank.NearEndFourthTranslate

/-!
# Semicanonical gluing and periodic winner transport

For the parameterized native relator recursion, semicanonical periodic
extension preserves every rational fractional-power bound exactly. The
rank-two theorem uses the actual bounded-run rank-one language. At a higher
current rank `r + 3`, the canonical sets are explicit inputs and the extension
premises concern only ranks at most `r + 2`. History rotation is derived from
those preceding laws. In particular, the bound `(n : ℚ) / 2 + 46` is preserved
without rounding. A sufficiently long actual current-root fraction also
supplies a literal twenty-eight-copy marker at nesting parameter fourteen.

Successful-scan transport is generic over the supplied `StageRaw.Input` and
its realized scan and signed-family data. The actual periodic label, table,
gap, and near-end adapters use the existing fifteen-nesting construction at
cutoff 491. Their shorter ambient windows do not change its relator sets or
construct native-fourteen winner families.

The native semicanonical domain is not identified with the new canonical
language. Full native-fourteen canonical gluing still requires winner-family
realization and complete decision-context transport. These results establish
no lower infinitude cutoff.
-/
