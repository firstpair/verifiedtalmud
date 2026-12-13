import VerifiedTalmud.Catalog

namespace Talmud.EvidencePreserved
open Catalog

/- SOURCE: Niddah 16b:9–10.
MODELING: Rav's lost-cloth ruling is defended by Rava's distinction between present knowledge and an available record. No presumption about the later result. -/

def evidence (p : Person) (existsProof : Prop) (recheck : Prop) := p=rava ∧ (¬existsProof → recheck)

def knowledge (knows : Prop) (recheck : Prop) := ¬knows → recheck

theorem caseDefeatingParity (knows : Prop) (existsProof : Prop) (recheck : Prop) : evidence rava existsProof recheck → ¬knows → ¬recheck → existsProof ∧ ¬knowledge knows recheck := by
  unfold evidence knowledge at *
  grind

theorem separatingConditions (knows : Prop) (existsProof : Prop) (recheck : Prop) : evidence rava existsProof recheck ∧ ¬knowledge knows recheck ↔ existsProof ∧ ¬knows ∧ ¬recheck := by
  unfold evidence knowledge at *
  grind

end Talmud.EvidencePreserved
