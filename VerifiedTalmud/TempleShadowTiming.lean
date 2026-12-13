import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 28b:5-6. Rava frames Rav Yosef’s timing question and the answer suggests delayed darkening of Temple walls.
MODEL: Use half-hour units from dawn. The first stage is at thirteen, completion at fifteen. Model the candidate wall signal at twelve plus a nonnegative delay d. This tests only the architectural reply.
-/
namespace Talmud.TempleShadowTiming
open Catalog

def test (v w : Person) (d s f : Nat) := v=«rava» ∧ w=«rav-yosef-b-chiyya» ∧ (s=13 ∧ f=15 ∧ s=12+d)

theorem criterion (d s f : Nat) (q : test «rava» «rav-yosef-b-chiyya» d s f) :
    d=1 ∧ f-s=2 ∧ f-(12+d)=2 := by
  simp [test,«rava»,«rav-yosef-b-chiyya»] at * <;> omega

theorem boundary (d f : Nat) :
    test «rava» «rav-yosef-b-chiyya» d (12+d) f ↔ f=15 ∧ d=1 := by
  simp [test,«rava»,«rav-yosef-b-chiyya»] at * <;> omega

end Talmud.TempleShadowTiming
