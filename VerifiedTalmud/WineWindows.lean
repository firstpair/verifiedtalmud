import VerifiedTalmud.Catalog

namespace Talmud.WineWindows
open Catalog

/- SOURCE: Bava Batra 96a:2–7.
MODELING: Index whole days from zero after inspection. Compare Johanan’s initial certainty of wine with Joshua ben Levi’s final certainty of vinegar. Test temporal consistency of combining them, apart from the Gemara’s separate sensory objection. -/

def certain (p : Person) (n day : Nat) :=
  day<n ∧ ((p=«rabbi-yochanan-b-napacha» ∧ day<3) ∨ (p=«rabbi-yehoshua-b-levi» ∧ n≤day+3))

theorem overlap (n : Nat) (h : n>0) : (∃ d, certain «rabbi-yochanan-b-napacha» n d ∧ certain «rabbi-yehoshua-b-levi» n d) ↔ n<6 := by
  have x : «rabbi-yochanan-b-napacha» ≠ «rabbi-yehoshua-b-levi» := by decide
  simp [certain,x,Ne.symm x]
  constructor
  · rintro ⟨d,h⟩; omega
  · intro y; exact ⟨n-3, by omega⟩

theorem middle (n : Nat) : (∃ d, d<n ∧ ¬certain «rabbi-yochanan-b-napacha» n d ∧ ¬certain «rabbi-yehoshua-b-levi» n d) ↔ 6<n := by
  have x : «rabbi-yochanan-b-napacha» ≠ «rabbi-yehoshua-b-levi» := by decide
  simp [certain,x,Ne.symm x]
  constructor
  · rintro ⟨d,h⟩; omega
  · intro y; exact ⟨3, by omega⟩

end Talmud.WineWindows
