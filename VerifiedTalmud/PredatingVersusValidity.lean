import VerifiedTalmud.Catalog

namespace Talmud.PredatingVersusValidity
open Catalog

/- SOURCE: Jerusalem Talmud Bava Batra 10:10:2.
MODELING: In the predated loan case distinguish Huna's rejection of the early date from invalidation of the document. Impose no loan requirement for late documents. Compare the quoted prozbol rule for both displacements. -/

def loan (p : Person) (dateOK : Prop) (valid : Prop) (earlier : Prop) := p=«rav-huna» ∧ (earlier → ¬dateOK ∧ valid)

def prosbul (valid : Prop) (earlier : Prop) := valid ↔ earlier

theorem falseDependency (dateOK : Prop) (valid : Prop) (earlier : Prop) : loan «rav-huna» dateOK valid earlier → earlier → ¬(valid → dateOK) ∧ prosbul valid earlier := by
  unfold loan prosbul at *
  grind

theorem limitOnLateDocuments (dateOK : Prop) (earlier : Prop) : ¬earlier → loan «rav-huna» dateOK True earlier ∧ loan «rav-huna» dateOK False earlier ∧ ¬prosbul True earlier ∧ prosbul False earlier := by
  unfold loan prosbul at *
  grind

end Talmud.PredatingVersusValidity
