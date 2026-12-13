import VerifiedTalmud.Catalog

namespace Talmud.OffspringAndFitness
open Catalog

/- SOURCE: Bekhorot 14b:12–13.
MODELING: Zeira's proposed need for a separate exclusion is tested against Rava's appeal to the vow standard. Assume that standard excludes the blemished case. -/

def proposal (p : Person) (inherited : Prop) (blemish : Prop) := p=«rav-zera» ∧ inherited ∧ blemish

def answer (p : Person) (blemish : Prop) (fit : Prop) (vowStandard : Prop) := p=rava ∧ (blemish → ¬vowStandard) ∧ (fit → vowStandard)

theorem sanctityWithoutEligibility (inherited : Prop) (blemish : Prop) (fit : Prop) (vowStandard : Prop) : proposal «rav-zera» inherited blemish → answer rava blemish fit vowStandard → inherited ∧ ¬fit ∧ ¬(inherited → fit) := by
  unfold proposal answer at *
  grind

theorem whereAPositiveCaseLeads (blemish : Prop) (fit : Prop) (vowStandard : Prop) : answer rava blemish fit vowStandard → fit → vowStandard ∧ ¬blemish := by
  unfold answer at *
  grind

end Talmud.OffspringAndFitness
