import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 93b:8-10. Rav Sheshet rejects equal conflicting pairs as the explanation for a definite reversal and infers initial acceptance of one witness.
MODEL: Restrict both reports to one or two witnesses. Encode definite reversal by the second pair against fewer witnesses.
-/
namespace Talmud.ReversalEvidence
open Catalog

def test (v : Person) (first last : Nat) := v=«rav-sheshet» ∧ 0<first ∧ first<last ∧ last=2

theorem reconstruct (a b : Nat) :
    test «rav-sheshet» a b ↔ a=1 ∧ b=2 := by
  simp [test] at * <;> omega

theorem fragile (a b n : Nat) (h : test «rav-sheshet» a b) :
    test «rav-sheshet» (a+n) b ↔ n=0 := by
  simp [test] at * <;> omega

end Talmud.ReversalEvidence
