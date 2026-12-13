import VerifiedTalmud.Catalog

namespace Talmud.ExpressPreference
open Catalog

/- SOURCE: Kiddushin 41a:8.
MODELING: Rav Yehuda's report, alternatively attributed to Eleazar, requires both maturity and the daughter's declared choice. Use only the two necessary conditions, separate from any further obligations. -/

def restriction (p : Person) (grown : Prop) (wants : Prop) (proceeds : Prop) := p=rav ∧ (proceeds → grown ∧ wants)

def ageOnly (grown : Prop) (proceeds : Prop) := proceeds → grown

theorem limitOfAgeAlone (grown : Prop) (wants : Prop) (proceeds : Prop) : ageOnly grown proceeds ∧ ¬restriction rav grown wants proceeds ↔ proceeds ∧ grown ∧ ¬wants := by
  unfold restriction ageOnly at *
  grind

theorem noAutomaticAct (grown : Prop) (wants : Prop) : restriction rav grown wants True ∧ restriction rav grown wants False ↔ grown ∧ wants := by
  unfold restriction at *
  grind

end Talmud.ExpressPreference
