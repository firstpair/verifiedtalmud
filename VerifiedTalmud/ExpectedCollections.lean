import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 125b:7. Rav Pappa excludes the added firstborn share in loans whether repaid in land or money.
MODEL: Measure only the property base for the extra share, keeping ordinary inheritance separate.
-/
namespace Talmud.ExpectedCollections
open Catalog

def test (v : Person) (held cash land base : Nat) := v=«rav-pappa» ∧ base+cash+land=held+cash+land

theorem reclassify (h c l b x y : Nat) (p : test «rav-pappa» h c l b) :
    test «rav-pappa» h x y b ∧ h+c+l-b=c+l := by
  simp [test] at * <;> omega

theorem mistake (h c l b : Nat) (p : test «rav-pappa» h c l b) :
    b=h+c+l ↔ c=0 ∧ l=0 := by
  simp [test] at * <;> omega

end Talmud.ExpectedCollections
