module

public import Erdos542.Defs

/-!
# Bridge to the upstream definitions of Erdős #542

`google-deepmind/formal-conjectures`, `FormalConjectures/ErdosProblems/542.lean`, defines
`Erdos542.IsLcmFree` and `Erdos542.uncovered`. The file is pinned at commit
`2b2948b71928c7ed08fd6f32622d83f8379fc77b` (last modified in commit
`d9f6ffa8dd7fc2b8b597dd1f7a824d27b12b88af`, SHA-256
`91a7566c2f25d64a87fd7b277f421f5775d1f63c3ab80fab7cb2cea8dbebf4f4`). The two definitions below
reproduce that text word for word in namespace `Erdos542`. `scripts/check_statements.py` compares
them against the verbatim vendored copy in `upstream/FormalConjectures-ErdosProblems-542.lean.txt`.

The two `rfl` theorems below prove that `Erdos542Proof.IsLcmFree` and `Erdos542Proof.uncovered`
from `Erdos542/Defs.lean` are definitionally equal to the upstream definitions. Thus every
theorem in this repository about `Erdos542Proof.IsLcmFree` is identically a theorem about the
upstream `Erdos542.IsLcmFree`.

This repository depends on Mathlib only and does not import the `formal-conjectures` package.
The open conjectures `erdos_542.variants.one_add_little_o` and `erdos_542.variants.only_two`
(for all `n`) are NOT proved here.
-/

@[expose] public section

namespace Erdos542

/-- A set `A ⊆ {1, …, n}` such that `lcm(a, b) > n` for all distinct `a, b ∈ A`. -/
def IsLcmFree (n : ℕ) (A : Finset ℕ) : Prop :=
  A ⊆ Finset.Icc 1 n ∧ (A : Set ℕ).Pairwise fun a b ↦ n < Nat.lcm a b

/-- The integers `1 ≤ m ≤ n` which are not divisible by any element of `A`. -/
def uncovered (n : ℕ) (A : Finset ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter fun m ↦ ∀ a ∈ A, ¬ a ∣ m

end Erdos542

namespace Erdos542Proof

/-- `Erdos542Proof.IsLcmFree` is definitionally equal (`rfl`) to upstream `Erdos542.IsLcmFree`. -/
theorem upstream_isLcmFree : Erdos542Proof.IsLcmFree = Erdos542.IsLcmFree := rfl

/-- `Erdos542Proof.uncovered` is definitionally equal (`rfl`) to upstream `Erdos542.uncovered`. -/
theorem upstream_uncovered : Erdos542Proof.uncovered = Erdos542.uncovered := rfl

end Erdos542Proof

end
