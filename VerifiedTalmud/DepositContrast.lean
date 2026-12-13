import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 47b:1-3. Rava questions why the teaching switches to a loan rather than contrasting deposits with different responsibility terms.
MODEL: Model only the proposed reading tested by the objection. A retained peruta suffices independently of responsibility.
-/
namespace Talmud.DepositContrast
open Catalog

def test (v : Person) (liable : Prop) (remaining : Nat) := v=«rava» ∧ (liable ∨ 1≤remaining)

theorem separate (n : Nat) :
    test «rava» True n ∧ ¬test «rava» False n ↔ n=0 := by
  simp [test] at * <;> omega

theorem equivalent (n : Nat) (r : Prop) :
    (test «rava» r n ↔ test «rava» True n) ↔ r ∨ 0<n := by
  simp [test] at * <;> grind

end Talmud.DepositContrast
