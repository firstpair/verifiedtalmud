import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 64b:21-22. Rava explains how both replies of Rav Yosef can be correct in distinct domains.
MODEL: In the stated domain split m selects marriage or repeated sanctions, otherwise the cycle or ox examples. Use counts of completed occurrences, without modeling enforcement.
-/
namespace Talmud.PresumptionDomainSplit
open Catalog

def test (v w : Person) (m : Prop) (n : Nat) := v=«rava» ∧ w=«rav-yosef-b-chiyya» ∧ ((m ∧ 2≤n) ∨ (¬m ∧ 3≤n))

theorem criterion (n : Nat) :
    test «rava» «rav-yosef-b-chiyya» True n ∧ ¬test «rava» «rav-yosef-b-chiyya» False n ↔ n=2 := by
  simp [test,«rava»,«rav-yosef-b-chiyya»] at * <;> grind

theorem boundary (n : Nat) (m : Prop) (h : ¬test «rava» «rav-yosef-b-chiyya» m n) :
    test «rava» «rav-yosef-b-chiyya» m (n+1) ↔ (m ∧ n=1 ∨ ¬m ∧ n=2) := by
  simp [test,«rava»,«rav-yosef-b-chiyya»] at * <;> grind

end Talmud.PresumptionDomainSplit
