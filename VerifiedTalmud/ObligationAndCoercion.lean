import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Ketubot 11:7:6. Shmuel restricts coercion. The discussion asks whether divorce after a support restriction lasting more than thirty days implies compulsion.
MODEL: Test an extra inference from duty to compulsion, holding independent coercive grounds separate. No practical decision.
-/
namespace Talmud.ObligationAndCoercion
open Catalog

def test (v : Person) (days : Nat) (independent transfer : Prop) := v=«shmuel-(amora)» ∧ (independent ∨ transfer ∧ 30<days)

theorem criterion (d : Nat) (i : Prop) :
    test «shmuel-(amora)» d i True ∧ ¬test «shmuel-(amora)» d i False ↔ 30<d ∧ ¬i := by
  simp [test] at * <;> grind

theorem boundary (d k : Nat) (h : d≤30) :
    test «shmuel-(amora)» (d+k) False True ↔ 30-d<k := by
  simp [test] at * <;> grind

end Talmud.ObligationAndCoercion
