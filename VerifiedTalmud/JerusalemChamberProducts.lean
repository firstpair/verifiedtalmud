import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 75b:11. Pappi transmits two readings interchanging three and thirty in a vision of Jerusalem.
MODEL: Take equal numbers of upper dwellings per unit and count only the upper dwellings.
-/
namespace Talmud.JerusalemChamberProducts
open Catalog

def test (v : Person) (units levels : Nat) := v=«rav-pappi» ∧ (units=3 ∧ levels=30 ∨ units=30 ∧ levels=3)

theorem criterion (u l : Nat) (_h : test «rav-pappi» u l) :
    u*l=90 ∧ u+l=33 := by
  simp [test] at * <;> grind

theorem boundary (u l a b : Nat) (_h : test «rav-pappi» u l) (_k : test «rav-pappi» a b) (_s : u<a) :
    a=10*u ∧ l=10*b := by
  simp [test] at * <;> grind

end Talmud.JerusalemChamberProducts
