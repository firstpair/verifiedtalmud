import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Taanit 4:6:4. Joshua ben Levi fasted both days. Levi observed the ninth plus the night of the tenth.
MODEL: Compare the interval after the ninth using an unspecified night length and a positive daylight period, ending exclusively.
-/
namespace Talmud.NinthAndTenth
open Catalog

def test (v : Person) (night daylight elapsed : Nat) := v=«rabbi-yehoshua-b-levi» ∧ elapsed<night+daylight ∨ v=«rabbi-levi» ∧ elapsed<night

theorem criterion (n d e : Nat) :
    test «rabbi-yehoshua-b-levi» n d e ∧ ¬test «rabbi-levi» n d e ↔ n≤e ∧ e<n+d := by
  simp [test,«rabbi-yehoshua-b-levi»,«rabbi-levi»] at * <;> grind

theorem boundary (n d : Nat) :
    (∀ e, test «rabbi-yehoshua-b-levi» n d e ↔ test «rabbi-levi» n d e) ↔ d=0 := by
  constructor
  · intro h
    have x := h n
    simp [test,«rabbi-yehoshua-b-levi»,«rabbi-levi»] at x <;> omega
  · rintro rfl e
    simp [test,«rabbi-yehoshua-b-levi»,«rabbi-levi»]

end Talmud.NinthAndTenth
