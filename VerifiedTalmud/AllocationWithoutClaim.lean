import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 130b:3-5. The challenge to Rav Hisda distinguishes adjudicating distribution of gifts from extraction of a payment.
MODEL: A court function j can consist in allocation a or extraction e. Model an enforceable personal demand c as necessary for extraction on the no-claimant explanation. Do not assume the converse.
-/
namespace Talmud.AllocationWithoutClaim
open Catalog

def test (v : Person) (j a e c : Prop) := v=«rav-chisda» ∧ ((j ↔ a ∨ e) ∧ (e → c))

theorem criterion (j a e c : Prop) (q : test «rav-chisda» j a e c) (h : ¬c) :
    (j ↔ a) ∧ ¬e := by
  simp [test] at * <;> grind

theorem boundary (a e c : Prop) (q : test «rav-chisda» True a e c) :
    (¬a → c) ∧ test «rav-chisda» True True False False := by
  simp [test] at * <;> grind

end Talmud.AllocationWithoutClaim
