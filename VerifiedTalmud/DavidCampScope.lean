import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 76b:17. The answer distinguishes David’s four hundred attendants from the class targeted by the lineage claim.
MODEL: Partition the relevant population into those subject to the claim and the four hundred considered potential exceptions. Test a universal claim conditional on treating each included attendant as a counterexample.
-/
namespace Talmud.DavidCampScope
open Catalog

def test (v w : Person) (c t i : Nat) := v=«rav» ∧ w=«king-david» ∧ (t=c+400 ∧ i≤400 ∧ c+i≤c)

theorem criterion (c t i : Nat) (q : test «rav» «king-david» c t i) :
    i=0 ∧ t-(c+i)=400 := by
  simp [test,«rav»,«king-david»] at * <;> grind

theorem boundary (c t k : Nat) (q : test «rav» «king-david» c t 0) (h : k≤400) :
    test «rav» «king-david» c t (400-k) ↔ k=400 := by
  simp [test,«rav»,«king-david»] at * <;> grind

end Talmud.DavidCampScope
