import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 97a:14. Ḥilkiya bar Tovi locates agreement below three and above ten handbreadths, with dispute between.
MODEL: Use integral heights and include both boundary values in the middle range. Compare only the region of disagreement.
-/
namespace Talmud.HeightBandsDisagreement
open Catalog

def test (v : Person) (height : Nat) := v=«hilqiah-b-tobi» ∧ ¬height<3 ∧ ¬10<height

theorem criterion (h : Nat) :
    test «hilqiah-b-tobi» h ∧ test «hilqiah-b-tobi» (h+7) ↔ h=3 := by
  simp [test] at * <;> grind

theorem boundary (h k : Nat) (_l : test «hilqiah-b-tobi» h) :
    ¬test «hilqiah-b-tobi» (h+k) ↔ 10-h<k := by
  simp [test] at * <;> grind

end Talmud.HeightBandsDisagreement
