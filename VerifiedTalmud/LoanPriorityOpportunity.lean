import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 71a:4. Rav Nahman transmits the priority even when the alternative earns interest.
MODEL: Model two eligible requests for the same principal with one available loan. Compare receipts from prioritised and alternative loans assuming full repayment.
-/
namespace Talmud.LoanPriorityOpportunity
open Catalog

def test (v : Person) (p i r a : Nat) := v=«rav-nachman-b-yaakov» ∧ (r=p ∧ a=p+i)

theorem criterion (p i r a : Nat) (h : test «rav-nachman-b-yaakov» p i r a) :
    a-r=i ∧ (r<a ↔ 0<i) := by
  simp [test] at * <;> grind

theorem boundary (p i r a j : Nat) (h : test «rav-nachman-b-yaakov» p i r a) :
    test «rav-nachman-b-yaakov» p (i+j) r (a+j) ∧ (a+j-r=i ↔ j=0) := by
  simp [test] at * <;> grind

end Talmud.LoanPriorityOpportunity
