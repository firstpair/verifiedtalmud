import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 99a:8-10. The response to Ḥanina of Sura posits a robe worth six obtained for three alongside another purchase.
MODEL: Use sela units in the Gemara’s example. Model satisfaction of the owner’s target by value regardless of the actual price.
-/
namespace Talmud.DiscountedRobe
open Catalog

def test (v : Person) (paid saved extra : Nat) := v=«rav-hanina-from-sura» ∧ paid+extra=6 ∧ paid+saved≥6

theorem characterize (p s x : Nat) (h : p+x=6) :
    test «rav-hanina-from-sura» p s x ↔ x≤s := by
  simp [test] at * <;> omega

theorem boundary (s : Nat) :
    test «rav-hanina-from-sura» 3 s 3 ∧ ¬test «rav-hanina-from-sura» 3 (s-1) 3 ↔ s=3 := by
  simp [test] at * <;> omega

end Talmud.DiscountedRobe
