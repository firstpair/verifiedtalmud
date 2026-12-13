import VerifiedTalmud.Catalog

namespace Talmud.HouseholdCounsel
open Catalog

/- SOURCE: Bava Metzia 59a:11.
MODELING: Helbo’s household attribution and Rava’s counsel. Treat its goal as conditional for comparison, with wealth counted as blessing only by explicit hypothesis. -/

def source (p : Person) (blessing : Prop) (throughWife : Prop) := p=«rabbi-helbo» ∧ (blessing → throughWife)

def goal (p : Person) (honor : Prop) (wealth : Prop) := p=rava ∧ (honor → wealth)

theorem bridgeToAttribution (blessing : Prop) (throughWife : Prop) (honor : Prop) (wealth : Prop) : source «rabbi-helbo» blessing throughWife → goal rava honor wealth → (wealth → blessing) → honor → throughWife := by
  unfold source goal at *
  grind

theorem bridgeNeeded  : source «rabbi-helbo» False False ∧ goal rava True True := by
  unfold source goal at *
  grind

end Talmud.HouseholdCounsel
