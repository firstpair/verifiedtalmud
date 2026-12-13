import VerifiedTalmud.Catalog

/-!
SOURCE: Shevuot 45b:12-13. Rav Sheshet infers from Rabbah bar Shmuel’s distinction between a wage dispute and a payment dispute.
MODEL: Test the inference before objections, with a timely claim, oath and proof of the contested rate separately.
-/
namespace Talmud.WorkerProofShift
open Catalog

def test (v w : Person) (t r o e : Prop) := v=«rav-sheshet» ∧ w=«rabbah-bar-shmuel» ∧ (t ∧ ((r ∧ e) ∨ (¬r ∧ o)))

theorem criterion (t o e : Prop) :
    test «rav-sheshet» «rabbah-bar-shmuel» t False o e ∧ ¬test «rav-sheshet» «rabbah-bar-shmuel» t True o e ↔ t ∧ o ∧ ¬e := by
  simp [test,«rav-sheshet»,«rabbah-bar-shmuel»] at * <;> grind

theorem boundary (t r o e : Prop) (h : t) :
    (test «rav-sheshet» «rabbah-bar-shmuel» t r o e ↔ test «rav-sheshet» «rabbah-bar-shmuel» t (¬r) o e) ↔ (o ↔ e) := by
  simp [test,«rav-sheshet»,«rabbah-bar-shmuel»] at * <;> grind

end Talmud.WorkerProofShift
