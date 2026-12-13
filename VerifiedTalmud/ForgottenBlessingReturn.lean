import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 53b:13-16. The clarification restricts the dispute about returning for a blessing to forgetfulness.
MODEL: For an otherwise obligated diner compare the strict return rule with permission to bless elsewhere after forgetting. The amoraic report has alternative attributions. Let d count remaining distance to the original place.
-/
namespace Talmud.ForgottenBlessingReturn
open Catalog

def test (s f : Prop) (d : Nat) := (¬s ∧ f) ∨ d=0

theorem criterion (f : Prop) (d : Nat) :
    test False f d ∧ ¬test True f d ↔ f ∧ 0<d := by
  simp [test] at * <;> grind

theorem boundary (s f : Prop) (d k : Nat) (h : ¬test s f d) :
    test s f (d-k) ↔ d≤k := by
  simp [test] at * <;> grind

end Talmud.ForgottenBlessingReturn
