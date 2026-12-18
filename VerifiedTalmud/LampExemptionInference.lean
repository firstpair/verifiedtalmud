import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.LampExemptionInference
open Catalog

/- SOURCE: Shabbat 21b:11–12.
MODELING: For the external Hanukkah lamp compare the proposed inference from Rabbi Yehuda's exemption with the burden objection. Low marks the proposed placement norm. -/

def exceptional (p : Person) (lamp : Prop) (exempt : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (lamp → exempt)

def argument (exempt : Prop) (low : Prop) (burden : Prop) := exempt → low ∨ burden

def attribution12 : List String := ["רבי", "יהודה", "אומר", "בנר", "חנוכה", "פטור", "אמר", "רבינא", "(משום", "דרבה)", "זאת", "אומרת", "נר", "חנוכה", "מצוה", "להניחה", "בתוך", "עשרה", "דאי", "ס\"ד", "למעלה", "מעשרה", "לימא", "ליה", "היה", "לך", "להניח", "למעלה", "מגמל", "ורוכבו", "ודילמא", "אי", "מיטרחא", "ליה", "טובא", "אתי", "לאימנועי", "ממצוה:"]

def participant (p : Person) : Bool :=
  if p = «ravina-unspecified» then decide ((attribution12.drop 7).take 1 = ["רבינא"]) else
  if p = «rabbah-b-nachmani» then decide ((attribution12.drop 9).take 1 = ["דרבה)"]) else
  false

theorem requiredAlternative (lamp : Prop) (exempt : Prop) (low : Prop) (burden : Prop) : (participant «ravina-unspecified» = true ∧
     participant «rabbah-b-nachmani» = true) ∧
    (exceptional «rabbi-yehudah-b-ilai» lamp exempt → lamp → argument exempt low burden → ¬low → burden) := by
  refine ⟨by decide, ?_⟩
  unfold exceptional argument at *
  grind

theorem independentTest (lamp : Prop) (exempt : Prop) (low : Prop) (burden : Prop) : (participant «ravina-unspecified» = true ∧
     participant «rabbah-b-nachmani» = true) ∧
    (exceptional «rabbi-yehudah-b-ilai» lamp exempt → lamp → ¬burden → (argument exempt low burden ↔ low)) := by
  refine ⟨by decide, ?_⟩
  unfold exceptional argument at *
  grind

end Talmud.LampExemptionInference
