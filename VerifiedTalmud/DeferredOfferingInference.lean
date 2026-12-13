import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 81a:10-11. Rava derives application to offerings from the absence of the additional liability.
MODEL: Assume absence of the family restriction would leave the second offering eligible and eligibility would trigger the additional liability.
-/
namespace Talmud.DeferredOfferingInference
open Catalog

def test (v : Person) (applies fit further : Prop) := v=«rava» ∧ (¬applies → fit) ∧ (fit → further)

theorem criterion (a f k : Prop) (h : test «rava» a f k) (n : ¬k) :
    a ∧ ¬f := by
  simp [test] at * <;> grind

theorem boundary (a f k : Prop) (h : test «rava» a f k) :
    ¬a ∨ f → k := by
  simp [test] at * <;> grind

end Talmud.DeferredOfferingInference
