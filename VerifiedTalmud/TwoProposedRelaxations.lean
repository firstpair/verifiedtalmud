import VerifiedTalmud.Catalog

namespace Talmud.TwoProposedRelaxations
open Catalog

/- SOURCE: Jerusalem Talmud Moed Katan 2:3:4.
MODELING: Read Abba bar Mamal's proposal as one conditional commitment covering both measures. No enactment or converse is inferred from his examples of frustrated aims. -/

def proposal (ally : Prop) (byWeight : Prop) (work : Prop) := ally → byWeight ∧ work

theorem splitVerdict (ally : Prop) (byWeight : Prop) (work : Prop) : proposal ally byWeight work → ¬(byWeight ↔ work) → ¬ally := by
  unfold proposal at *
  grind

theorem jointAcceptanceCannotCertifyAVote (byWeight : Prop) (work : Prop) : byWeight → work → proposal True byWeight work ∧ proposal False byWeight work := by
  unfold proposal at *
  grind

end Talmud.TwoProposedRelaxations
