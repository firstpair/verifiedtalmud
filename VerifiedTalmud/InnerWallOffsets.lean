import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 25a:5-6. Rabba uses departure from lavud. Rava requires four handbreadths.
MODEL: Count tenths of a handbreadth for the new residential partition.
-/
namespace Talmud.InnerWallOffsets
open Catalog

def test (v : Person) (gap : Nat) := (if v=«rabbah-b-nachmani» then 30 else 40)≤gap

theorem split (g : Nat) :
    (test «rabbah-b-nachmani» g ∧ ¬test «rava» g) ↔ g/10=3 := by
  simp [test,«rabbah-b-nachmani»,«rava»] at * <;> omega

theorem shift (g k : Nat) (h : test «rabbah-b-nachmani» g) (p : ¬test «rava» g) :
    test «rava» (g+k) ↔ 10-g%10≤k := by
  simp [test,«rabbah-b-nachmani»,«rava»] at * <;> omega

end Talmud.InnerWallOffsets
