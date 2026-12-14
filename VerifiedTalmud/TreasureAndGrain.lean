import VerifiedTalmud.Catalog

namespace Talmud.TreasureAndGrain
open Catalog

/- SOURCE: Shabbat 31a:11.
MODELING: Rava's comparison under successful answers and completed transport. Read salt as the preservative and value the delivery by the master's response. -/

def judgment (p : Person) (questions : Prop) (fear : Prop) (accepted : Prop) := p=rava ∧ (questions → (accepted ↔ fear))

def storage (wheat : Prop) (salt : Prop) (valued : Prop) := wheat → (valued ↔ salt)

theorem preservativeCorrespondence (questions : Prop) (fear : Prop) (accepted : Prop) (wheat : Prop) (salt : Prop) (valued : Prop) : judgment rava questions fear accepted → storage wheat salt valued → questions → wheat → ((accepted ↔ valued) ↔ (fear ↔ salt)) := by
  unfold judgment storage at *
  grind

theorem successAloneFails (questions : Prop) (fear : Prop) (accepted : Prop) (wheat : Prop) (salt : Prop) (valued : Prop) : judgment rava questions fear accepted → storage wheat salt valued → questions → wheat → ¬salt → ¬fear → ¬accepted ∧ ¬valued := by
  unfold judgment storage at *
  grind

end Talmud.TreasureAndGrain
