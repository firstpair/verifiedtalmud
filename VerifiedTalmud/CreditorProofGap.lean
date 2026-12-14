import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 104a:18-21. Rav Sheshet answers his own objection by introducing acknowledgment of the debt.
MODEL: Use only the two proposed evidentiary routes for each claimant, without deciding the law of waiver. Assume both claimants have collection support.
-/
namespace Talmud.CreditorProofGap
open Catalog

def test (v : Person) (d a c b : Prop) := v=«rav-sheshet» ∧ ((d ∨ a) ∧ (c ∨ b))

theorem criterion (d a c b : Prop) (q : test «rav-sheshet» d a c b) (h : ¬d) (k : ¬c) :
    a ∧ b ∧ ¬test «rav-sheshet» d False c b := by
  simp [test] at * <;> grind

theorem boundary (d a c b : Prop) (q : test «rav-sheshet» d a c b) :
    test «rav-sheshet» False a c b ∧ test «rav-sheshet» d a False b ↔ a ∧ b := by
  simp [test] at * <;> grind

end Talmud.CreditorProofGap
