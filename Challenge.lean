module

public import Mathlib

/-!
Upstream: https://github.com/google-deepmind/formal-conjectures/blob/017f9f77ee753c7a00de0171c9f73a19832b4e89/FormalConjectures/Arxiv/0805.3777/TensorRank.lean
-/

@[expose] public section

namespace Arxiv.«0805.3777»

/--
`IsMaxRank ds r` says that `r` is the maximal rank of a complex tensor of format `ds`: every such
tensor has rank at most `r`, and some tensor has rank `r`.
-/
def IsMaxRank (ds : List ℕ) (r : ℕ) : Prop :=
  IsGreatest (Set.range fun T : Holor ℂ ds => T.cprank) r

/-- The maximal rank of a $2 \times m \times n$ tensor is $m + \min(m, \lfloor n/2 \rfloor)$
[Fri12, (5.13)]; equivalently [BFZ24, (4.9)]. -/
theorem isMaxRank_two {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    IsMaxRank [2, m, n] (m + min m (n / 2)) := by
  sorry

end Arxiv.«0805.3777»
