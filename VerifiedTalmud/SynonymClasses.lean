import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 63b:1-2. Abaye reduces twenty-five bird entries to twenty-four by a second synonym identification.
MODEL: Start after the first identification. Additional records and disjoint pair mergers are bookkeeping controls, not further identifications.
-/
namespace Talmud.SynonymClasses
open Catalog

def test (v : Person) (added paired : Nat) := v=«abaye» ∧ paired≤25+added ∧ 25+added-paired=24

theorem balance (a p : Nat) :
    test «abaye» a p ↔ p=a+1 := by
  simp [test] at * <;> omega

theorem sourceCase (p : Nat) (h : test «abaye» 0 p) :
    p=1 ∧ ¬test «abaye» 1 p := by
  simp [test] at * <;> omega

end Talmud.SynonymClasses
