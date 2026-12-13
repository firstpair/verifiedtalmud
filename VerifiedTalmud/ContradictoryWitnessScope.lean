import VerifiedTalmud.Catalog

namespace Talmud.ContradictoryWitnessScope
open Catalog

/- SOURCE: Bava Batra 31b:3–4.
MODELING: Under Huna's rehabilitation compare the broad application with Rava's limit to different testimony. Hisda's general rejection is treated separately. -/

def broad (p : Person) (separately : Prop) := p=«rav-huna» ∧ separately

def limited (p : Person) (separately : Prop) (newMatter : Prop) := p=rava ∧ separately ∧ newMatter

theorem separatingWitness (separately : Prop) (newMatter : Prop) : broad «rav-huna» separately ∧ ¬limited rava separately newMatter ↔ separately ∧ ¬newMatter := by
  unfold broad limited at *
  grind

theorem middlePosition (separately : Prop) : separately → limited rava separately True ∧ broad «rav-huna» separately ∧ ¬limited rava separately False := by
  unfold broad limited at *
  grind

end Talmud.ContradictoryWitnessScope
