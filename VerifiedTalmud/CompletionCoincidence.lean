import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 71b:3-5. Rava answers the objection to Rabbi Meir’s payment ruling by postponing the prohibition until completion.
MODEL: Let p be onset of the restriction and c completion. Consider only the objection that value was already lost before c, assuming onset no later than c. This does not derive payment from timing alone.
-/
namespace Talmud.CompletionCoincidence
open Catalog

def test (v w : Person) (p c : Nat) := v=«rava» ∧ w=«rabbi-meir» ∧ (p≤c ∧ ¬(p<c))

theorem criterion (p c d : Nat) (q : test «rava» «rabbi-meir» p c) :
    test «rava» «rabbi-meir» (p+d) (c+d) ∧ (test «rava» «rabbi-meir» p (c+d) ↔ d=0) := by
  simp [test,«rava»,«rabbi-meir»] at * <;> grind

theorem boundary (p c d : Nat) (h : p<c) :
    test «rava» «rabbi-meir» (p+d) c ↔ d=c-p := by
  simp [test,«rava»,«rabbi-meir»] at * <;> grind

end Talmud.CompletionCoincidence
