import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Orlah 2:5:8. The dish with one olive of wine distinguishes Rabbi Zeira’s full-dish case from Rabbi Abba bar Mamal’s combined measure.
MODEL: Take edible amounts in exact units, with the wine measure positive and no larger than the dish. Compare this example only.
-/
namespace Talmud.WineDishPortions
open Catalog

def test (v : Person) (d q x : Nat) := 0<q ∧ q≤d ∧ x≤d ∧ (v=«rav-zera» ∧ d≤x ∨ v=«rebbi-abba-b-rebbi-mamal» ∧ q≤x)

theorem criterion (d q x : Nat) :
    test «rebbi-abba-b-rebbi-mamal» d q x ∧ ¬test «rav-zera» d q x ↔ 0<q ∧ q≤x ∧ x<d := by
  simp [test,«rav-zera»,«rebbi-abba-b-rebbi-mamal»] at * <;> grind

theorem boundary (d q : Nat) :
    (∃ x, test «rebbi-abba-b-rebbi-mamal» d q x ∧ ¬test «rav-zera» d q x) ↔ 0<q ∧ q<d := by
  constructor
  · rintro ⟨x,h⟩
    have z := (criterion d q x).mp h
    omega
  · intro h
    exact ⟨q,(criterion d q q).mpr (by omega)⟩

end Talmud.WineDishPortions
