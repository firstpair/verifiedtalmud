import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 79a:2. Rav Yehuda places the settling quantity of a large date above an egg.
MODEL: Test this reported position in common discrete volume ticks, before later challenges.
-/
namespace Talmud.LargeDateBound
open Catalog

def test (v : Person) (egg date amount : Nat) := v=«rav-yehudah-b-yechezkel» ∧ egg<date ∧ date≤amount

theorem possible (e a : Nat) :
    (∃ d, test «rav-yehudah-b-yechezkel» e d a) ↔ e<a := by
  constructor
  · rintro ⟨d,h⟩; simp [test] at h; omega
  · intro h; exact ⟨e+1,by simp [test]; omega⟩

theorem unique (e d a : Nat) (h : test «rav-yehudah-b-yechezkel» e d a) :
    ¬test «rav-yehudah-b-yechezkel» e (d+1) a ∧ ¬test «rav-yehudah-b-yechezkel» e (d-1) a ↔ a=e+1 := by
  simp [test] at * <;> omega

end Talmud.LargeDateBound
