import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 45b:9. Rava’s appointment of Rav Mari bar Rachel is defended by reference to the maternal lineage.
MODEL: Model the cited sufficient condition m for recognition b together with the requirement of recognition for appointment a. Do not assume that being eligible requires appointment or that the maternal test is exhaustive.
-/
namespace Talmud.MariAppointmentEvidence
open Catalog

def test (v w : Person) (m b a : Prop) := v=«rava» ∧ w=«rav-mari-b-rachel» ∧ ((m → b) ∧ (a → b))

theorem criterion (m a : Prop) :
    test «rava» «rav-mari-b-rachel» m False a ↔ ¬m ∧ ¬a := by
  simp [test,«rava»,«rav-mari-b-rachel»] at * <;> grind

theorem boundary (m b : Prop) (q : test «rava» «rav-mari-b-rachel» m b True) :
    test «rava» «rav-mari-b-rachel» m b False ∧ test «rava» «rav-mari-b-rachel» (¬m) b True := by
  simp [test,«rava»,«rav-mari-b-rachel»] at * <;> grind

end Talmud.MariAppointmentEvidence
