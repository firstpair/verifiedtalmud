import VerifiedTalmud.Catalog

/-!
SOURCE: Sukkah 43b:10-11. Rav Nahman transmits willow and Rabbi Elazar is cited for lulav in the same circuit schedule.
MODEL: Count circuits over n ordinary days and one seventh day. Assume a single identification throughout and separate willow and lulav totals, without deciding which report prevails.
-/
namespace Talmud.AltarCircuitInventory
open Catalog

def test (v : Person) (n x y : Nat) := (v=«rav-nachman-b-yaakov» ∧ x=n+7 ∧ y=0) ∨ (v=«rabbi-elazar-b-pedat» ∧ y=n+7 ∧ x=0)

theorem criterion (n x y : Nat) (h : test «rav-nachman-b-yaakov» n x y ∨ test «rabbi-elazar-b-pedat» n x y) :
    x+y=n+7 ∧ (x=0 ↔ 0<y) := by
  simp [test,«rav-nachman-b-yaakov»,«rabbi-elazar-b-pedat»] at * <;> grind

theorem boundary (n x y : Nat) (h : test «rav-nachman-b-yaakov» n x y) :
    test «rabbi-elazar-b-pedat» n y x ∧ ¬test «rabbi-elazar-b-pedat» n x y ∧ (x+y=13 ↔ n=6) := by
  simp [test,«rav-nachman-b-yaakov»,«rabbi-elazar-b-pedat»] at * <;> grind

end Talmud.AltarCircuitInventory
