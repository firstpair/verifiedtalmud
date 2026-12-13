import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 75b:17-20. Rav Aḥa son of Rav Ika locates the dispute in refutability. Sumakhos accepts even testimony lacking that property.
MODEL: Hold the admission issue fixed. Compare otherwise sufficient witnesses under the suggested explanation.
-/
namespace Talmud.WitnessRefutability
open Catalog

def test (v : Person) (proponent : Person) (qualified _refutable : Prop) := v=«rav-aha-b-rav-iqa» ∧ proponent=«sumkhos» ∧ qualified

theorem gap (q r : Prop) :
    (test «rav-aha-b-rav-iqa» «sumkhos» q r ∧ ¬(q ∧ r)) ↔ q ∧ ¬r := by
  simp [test,«sumkhos»,«rav-aha-b-rav-iqa»] at * <;> grind

theorem repair (q r : Prop) :
    ((q ∧ r) ∨ (test «rav-aha-b-rav-iqa» «sumkhos» q r ∧ ¬r)) ↔ test «rav-aha-b-rav-iqa» «sumkhos» q r := by
  simp [test,«sumkhos»,«rav-aha-b-rav-iqa»] at * <;> grind

end Talmud.WitnessRefutability
