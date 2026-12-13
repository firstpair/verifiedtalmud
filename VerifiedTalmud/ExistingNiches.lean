import VerifiedTalmud.Catalog

namespace Talmud.ExistingNiches
open Catalog

/- SOURCE: Jerusalem Talmud Moed Katan 1:6:2.
MODELING: Compare stated examples of preparing an existing niche. Use positive widening and lengthening as separate changes. Count sides along a dimension, so two different dimensions need not be extended in the same direction. The amounts measure totals over the sides and individual changes may be fractional. On a narrow reading of the one-side description test Hiyya’s express extension to two sides. This does not establish rejection of every unmentioned case. -/

def illustrated (p : Person) (l w sides : Nat) :=
  0 < l ∧ 0 < w ∧ (sides = 1 ∨ (p = «rabbi-chiyya» ∧ sides = 2))

theorem added (a b n : Nat) :
    (illustrated «rabbi-chiyya» a b n ∧ ¬illustrated «rabbi-yehoshua-b-levi» a b n)
      ↔ 0 < a ∧ 0 < b ∧ n = 2 := by
  have ne : «rabbi-yehoshua-b-levi» ≠ «rabbi-chiyya» := by decide
  unfold illustrated
  grind

theorem threshold (k : Nat) :
    (∃ x y, x+y = k ∧ illustrated «rabbi-chiyya» x y 2) ↔ 2 ≤ k := by
  simp only [illustrated]
  constructor
  · rintro ⟨_,_,_,_,_,_⟩
    omega
  · intro h
    exact ⟨1,k-1,by omega,by omega,by omega,by simp⟩

theorem noTotals :
    ¬∃ f : Nat → Prop, ∀ x y, f (x+y) ↔ illustrated «rabbi-chiyya» x y 1 := by
  rintro ⟨f,h⟩
  have a := h 1 1
  have b := h 0 2
  simp [illustrated] at a b
  contradiction

end Talmud.ExistingNiches
