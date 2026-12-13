import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 113a:15-17. Samuel’s first report is reconciled by separating agreement about personal status from disagreement about a provisional offering.
MODEL: Model the two reports on the same assumed uncertainty. The first requires a further two-piece condition, the second does not. No identification of the Tanna with the later amora.
-/
namespace Talmud.PartialAgreementUncertainty
open Catalog

def test (v : Person) (r t d : Prop) := v=«shmuel-(amora)» ∧ (d ∧ (¬r ∨ t))

theorem criterion (t d : Prop) :
    test «shmuel-(amora)» False t d ∧ ¬test «shmuel-(amora)» True t d ↔ d ∧ ¬t := by
  simp [test] at * <;> grind

theorem boundary (r t d : Prop) (h : test «shmuel-(amora)» r t d) :
    test «shmuel-(amora)» (¬r) t d ↔ t := by
  simp [test] at * <;> grind

end Talmud.PartialAgreementUncertainty
