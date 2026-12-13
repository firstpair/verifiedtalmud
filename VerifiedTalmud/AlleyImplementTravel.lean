import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Eruvin 6:8:7. Yoḥanan permits carrying throughout the alley. Rav restricts movement to four cubits.
MODEL: Consider objects initially resting there and straight distances from the initial point within the same alley. Track distance only.
-/
namespace Talmud.AlleyImplementTravel
open Catalog

def test (v : Person) (available distance : Nat) := distance≤available ∧ (v=«rabbi-yochanan-b-napacha» ∨ v=«rav» ∧ distance≤4)

theorem criterion (a d : Nat) :
    test «rabbi-yochanan-b-napacha» a d ∧ ¬test «rav» a d ↔ 4<d ∧ d≤a := by
  simp [test,«rabbi-yochanan-b-napacha»,«rav»] at * <;> grind

theorem boundary (a : Nat) :
    (∀ d, test «rabbi-yochanan-b-napacha» a d ↔ test «rav» a d) ↔ a≤4 := by
  constructor
  · intro h
    have := h a
    simp [test,«rabbi-yochanan-b-napacha»,«rav»] at this <;> omega
  · intro h d
    simp [test,«rabbi-yochanan-b-napacha»,«rav»] <;> grind

end Talmud.AlleyImplementTravel
