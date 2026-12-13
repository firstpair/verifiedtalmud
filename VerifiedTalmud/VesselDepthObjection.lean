import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 100b:10. Rav Nahman questions Rav Huna’s ruling when water may be shallower than ten.
MODEL: Use the reported travel lower bound. Treat a potentially shallower point separately from the navigable path, without asserting actual depth.
-/
namespace Talmud.VesselDepthObjection
open Catalog

def test (v w : Person) (d p : Nat) := v=«rav-nachman-b-yaakov» ∧ w=«rav-huna» ∧ (10≤d ∧ p≤d)

theorem criterion (d p : Nat) (q : test «rav-nachman-b-yaakov» «rav-huna» d p) :
    p<10 ↔ d-10<d-p := by
  simp [test,«rav-nachman-b-yaakov»,«rav-huna»] at * <;> grind

theorem boundary (d p : Nat) (q : test «rav-nachman-b-yaakov» «rav-huna» d p) (h : p<10) :
    p<d ∧ ¬test «rav-nachman-b-yaakov» «rav-huna» p p ∧ test «rav-nachman-b-yaakov» «rav-huna» d 10 := by
  simp [test,«rav-nachman-b-yaakov»,«rav-huna»] at * <;> grind

end Talmud.VesselDepthObjection
