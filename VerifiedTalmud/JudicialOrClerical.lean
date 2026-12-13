import VerifiedTalmud.Catalog

namespace Talmud.JudicialOrClerical
open Catalog

/- SOURCE: Ketubot 104b:14–16.
MODELING: Rava excludes a judicial misunderstanding from the proposed scribal remedy. Hold other requirements for the later produce claim fixed. Assume a purely clerical omission can be supplied for this comparison. -/

def claim (p : Person) (error : Prop) (judicial : Prop) (announcement : Prop) := p=rava ∧ announcement ∧ ¬(error ∧ judicial)

def broad (announcement : Prop) := announcement

theorem failedAnalogy (error : Prop) (judicial : Prop) (announcement : Prop) : broad announcement ∧ ¬claim rava error judicial announcement ↔ announcement ∧ error ∧ judicial := by
  unfold claim broad at *
  grind

theorem whenClassificationMatters (error : Prop) (announcement : Prop) : ¬(claim rava error True announcement ↔ claim rava error False announcement) ↔ error ∧ announcement := by
  unfold claim at *
  grind

end Talmud.JudicialOrClerical
