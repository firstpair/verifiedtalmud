import VerifiedTalmud.Catalog

namespace Talmud.TwoMeasuresOfProsperity
open Catalog

/- SOURCE: Horayot 10b:6.
MODELING: In Rava's exchange use affirmative answers on both tractates for mastery and the reported field purchase for modest prosperity. Test the evidence of coexistence, not a causal law. -/

def mastery (p : Person) (first : Prop) (second : Prop) := p=rava ∧ first ∧ second

def combined (first : Prop) (second : Prop) (field : Prop) := first ∧ second ∧ field

theorem missingAnswer (first : Prop) (second : Prop) (field : Prop) : mastery rava first second ∧ ¬combined first second field ↔ first ∧ second ∧ ¬field := by
  unfold mastery combined at *
  grind

theorem independentEvidence (first : Prop) (second : Prop) (field : Prop) : first → field → ((mastery rava first second ∧ combined first second field) ↔ second) := by
  unfold mastery combined at *
  grind

end Talmud.TwoMeasuresOfProsperity
