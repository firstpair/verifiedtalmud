import VerifiedTalmud.Catalog

namespace Talmud.SpiceNames
open Catalog

/- SOURCE: Jerusalem Orlah 2:5:1–6.
MODELING: Retain the asymmetry in the transmitted counts. Compare
the anonymous and Shimon clauses only where each explicitly speaks.
The later discussion of estimates supplies alternative rationales,
including a question about cumin. -/

def combines (names kinds : Nat) :=
  ((names = 2 ∨ names = 3) ∧ kinds = 1) ∨ (names = 1 ∧ kinds = 3)
def refuses (sage : Person) (names kinds : Nat) :=
  sage = «shimon-bar-yochai» ∧
    (((names = 2 ∨ names = 3) ∧ kinds = 1) ∨ (names = 1 ∧ kinds = 2))

theorem actualDisagreement (n k : Nat) :
    (combines n k ∧ refuses «shimon-bar-yochai» n k) ↔
      k = 1 ∧ 2 ≤ n ∧ n ≤ 3 := by
  simp [combines,refuses]
  omega

theorem incompleteOverlap (n k : Nat) :
    (combines n k ↔ ¬ refuses «shimon-bar-yochai» n k) ↔
      n = 1 ∧ (k = 2 ∨ k = 3) := by
  simp [combines,refuses]
  omega

theorem lostDimension :
    ¬ ∃ f : Nat → Prop, ∀ n k, 0 < n → 0 < k →
      (f (n+k) ↔ combines n k ∧ refuses «shimon-bar-yochai» n k) := by
  rintro ⟨_,h⟩
  have a := h 2 1 (by decide) (by decide)
  have b := h 1 2 (by decide) (by decide)
  rw [actualDisagreement] at a b
  exact (by decide : ¬ (2 = 1 ∧ 2 ≤ 1 ∧ 1 ≤ 3)) (b.mp (a.mpr (by decide)))

def sweetenerCase (via teacher : Person) (sweet sameTaste customary : Prop) :=
  via = «rabbi-abahu» ∧ teacher = «rabbi-elazar-b-pedat» ∧
    (sweet → sameTaste ∧ customary)

theorem rivalTests (s same customary : Prop)
    (h : sweetenerCase «rabbi-abahu» «rabbi-elazar-b-pedat» s same customary) :
    (same ↔ customary) ↔ (¬ s → (same ↔ customary)) := by
  unfold sweetenerCase at h
  grind

theorem unresolved :
    ∃ a b, sweetenerCase «rabbi-abahu» «rabbi-elazar-b-pedat» False a b ∧ ¬ (a ↔ b) := by
  exact ⟨True,False,⟨rfl,rfl,False.elim⟩,fun h => h.mp trivial⟩

end Talmud.SpiceNames
