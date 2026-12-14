import VerifiedTalmud.Catalog

/-!
SOURCE: Taanit 22a:15. Rav Pappa locates the two-person comparison in the marsh.
MODEL: In the discussed comparison use one or two as the reported count consumed. Test the apparent transfer of an outside classification as a proposed rule, not a general prediction.
-/
namespace Talmud.MarshContextInference
open Catalog

def test (v : Person) (m : Prop) (n : Nat) := v=«rav-pappa» ∧ (1≤n ∧ n≤2 ∧ (m → n=1))

theorem criterion (n : Nat) :
    test «rav-pappa» False n ∧ ¬test «rav-pappa» True n ↔ n=2 := by
  simp [test] at * <;> grind

theorem boundary (m : Prop) (n : Nat) (h : test «rav-pappa» m n) :
    (test «rav-pappa» m (n+1) ↔ n=1 ∧ ¬m) := by
  simp [test] at * <;> grind

end Talmud.MarshContextInference
