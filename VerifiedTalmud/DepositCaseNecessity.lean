import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 37b:10-11. The need to state both disputes reflects possible loss on breaking the larger vessel.
MODEL: Let m and k mean agreement with Rabbi Yose’s impoundment in the money and vessel cases. Test the two conjectured limits of disagreement, requiring an objector only in the first or a supporter only in the second.
-/
namespace Talmud.DepositCaseNecessity
open Catalog

def test (v : Person) (m k : Prop) := v=«rabbi-yose-b-chalafta» ∧ ((m → k))

theorem criterion (m k : Prop) :
    test «rabbi-yose-b-chalafta» m k ∧ ¬test «rabbi-yose-b-chalafta» k m ↔ ¬m ∧ k := by
  simp [test] at * <;> grind

theorem boundary (m : Prop) :
    (test «rabbi-yose-b-chalafta» m False ∧ test «rabbi-yose-b-chalafta» m True) ↔ ¬m := by
  simp [test] at * <;> grind

end Talmud.DepositCaseNecessity
