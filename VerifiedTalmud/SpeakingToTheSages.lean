import VerifiedTalmud.Catalog

namespace Talmud.SpeakingToTheSages
open Catalog

/- SOURCE: Temurah 18b:18–19.
MODELING: Test Rav Hisda's reconstruction as an argument on the Sages' premise. Proceeds denotes use of the sale route in their scenario. SelfAllowed concerns the speaker's own position. Leave the variant personal names unassigned. The printed Hebrew has Elazar at the opening where the English gives Eliezer. -/

def reply (p : Person) (selfAllowed : Prop) (individual : Prop) (proceeds : Prop) := p=«rav-chisda» ∧ selfAllowed ∧ (proceeds → individual)

def sages (individual : Prop) (proceeds : Prop) := proceeds → ¬individual

def inference (selfAllowed : Prop) (proceeds : Prop) := proceeds → ¬selfAllowed

theorem argumentFromConcession (selfAllowed : Prop) (individual : Prop) (proceeds : Prop) : reply «rav-chisda» selfAllowed individual proceeds → proceeds → individual ∧ ¬inference selfAllowed proceeds := by
  unfold reply inference at *
  grind

theorem realDisagreement (selfAllowed : Prop) (individual : Prop) (proceeds : Prop) : reply «rav-chisda» selfAllowed individual proceeds → (sages individual proceeds ↔ ¬proceeds) := by
  unfold reply sages at *
  grind

end Talmud.SpeakingToTheSages
