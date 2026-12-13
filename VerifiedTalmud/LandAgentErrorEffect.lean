import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 99b:8-10. Rav Nahman distinguishes increasing the buyer count from an agent’s harmful pricing error.
MODEL: Track only these objections to authority in the stated land sale. Compare a positive number of buyers with a pricing error by an agent rather than the owner. Take one hundred as illustrative, not a ceiling.
-/
namespace Talmud.LandAgentErrorEffect
open Catalog

def test (v : Person) (a e : Prop) (n : Nat) := v=«rav-nachman-b-yaakov» ∧ (0<n ∧ (a → ¬e))

theorem criterion (e : Prop) (n : Nat) :
    test «rav-nachman-b-yaakov» False e n ∧ ¬test «rav-nachman-b-yaakov» True e n ↔ 0<n ∧ e := by
  simp [test] at * <;> grind

theorem boundary (e : Prop) (n : Nat) (h : test «rav-nachman-b-yaakov» True e n) :
    test «rav-nachman-b-yaakov» True e (n+99) ∧ ¬test «rav-nachman-b-yaakov» True (¬e) (n+99) := by
  simp [test] at * <;> grind

end Talmud.LandAgentErrorEffect
