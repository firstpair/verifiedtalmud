import VerifiedTalmud.Catalog

namespace Talmud.FattenedOxQuestion
open Catalog

/- SOURCE: Avodah Zarah 16a:7.
MODELING: The question is posed independently to both sides. Use the English contextual gloss on the earlier damaged-animal dispute as a possible analogy, not an answer. Transfer means both earlier rulings would apply to this different animal. -/

def analogy (p : Person) (transfers : Prop) (yehudaAllows : Prop) (sagesAllow : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (transfers → yehudaAllows ∧ ¬sagesAllow)

def convergence (yehudaAllows : Prop) (sagesAllow : Prop) := yehudaAllows ↔ sagesAllow

theorem agreementWouldDefeatTransfer (transfers : Prop) (yehudaAllows : Prop) (sagesAllow : Prop) : analogy «rabbi-yehudah-b-ilai» transfers yehudaAllows sagesAllow → convergence yehudaAllows sagesAllow → ¬transfers := by
  unfold analogy convergence at *
  grind

theorem failureToTransferIsNotADecision (transfers : Prop) : ¬transfers → analogy «rabbi-yehudah-b-ilai» transfers True True ∧ analogy «rabbi-yehudah-b-ilai» transfers False False ∧ analogy «rabbi-yehudah-b-ilai» transfers False True := by
  unfold analogy at *
  grind

end Talmud.FattenedOxQuestion
