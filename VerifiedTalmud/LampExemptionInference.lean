import VerifiedTalmud.Catalog

namespace Talmud.LampExemptionInference
open Catalog

/- SOURCE: Shabbat 21b:11–12.
MODELING: For the external Hanukkah lamp compare the proposed inference from Rabbi Yehuda's exemption with the burden objection. Low marks the proposed placement norm. -/

def exceptional (p : Person) (lamp : Prop) (exempt : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (lamp → exempt)

def argument (exempt : Prop) (low : Prop) (burden : Prop) := exempt → low ∨ burden

theorem requiredAlternative (lamp : Prop) (exempt : Prop) (low : Prop) (burden : Prop) : exceptional «rabbi-yehudah-b-ilai» lamp exempt → lamp → argument exempt low burden → ¬low → burden := by
  unfold exceptional argument at *
  grind

theorem independentTest (lamp : Prop) (exempt : Prop) (low : Prop) (burden : Prop) : exceptional «rabbi-yehudah-b-ilai» lamp exempt → lamp → ¬burden → (argument exempt low burden ↔ low) := by
  unfold exceptional argument at *
  grind

end Talmud.LampExemptionInference
