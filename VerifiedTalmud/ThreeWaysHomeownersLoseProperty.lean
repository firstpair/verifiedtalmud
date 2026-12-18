import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 38b:7. The flags mark freeing one’s slaves, surveying one’s property on Shabbat, and holding the Shabbat meal during the lecture. Surveying property on Shabbat and fixing the Shabbat meal at the time of the lecture each impoverish the homeowner as well. -/
namespace Talmud.ThreeWaysHomeownersLoseProperty
open Catalog

def words : List String := ["אמר", "רבה", "בהני", "תלת", "מילי", "נחתי", "בעלי", "בתים", "מנכסיהון", "דמפקי", "עבדייהו", "לחירותא", "ודסיירי", "נכסייהו", "בשבתא", "ודקבעי", "סעודתייהו", "בשבתא", "בעידן", "בי", "מדרשא", "דא\"ר", "חייא", "בר", "אבא", "א\"ר", "יוחנן", "שתי", "משפחות", "היו", "בירושלים", "אחת", "קבעה", "סעודתא", "בשבתא", "ואחת", "קבעה", "סעודתא", "בערב", "שבת", "ושתיהן", "נעקרו"]

abbrev causesLoss (freesSlaves surveysOnShabbat mealDuringLecture : Bool) := freesSlaves || surveysOnShabbat || mealDuringLecture

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 1).take 1 = ["רבה"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 21).take 4 = ["דא\"ר", "חייא", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 25).take 2 = ["א\"ר", "יוחנן"]) else
  false

theorem textualCase  :
    (participant «rabbi-chiyya-b-abba» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    ((inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 9).take 3 = ["דמפקי", "עבדייהו", "לחירותא"]) ∧
    (causesLoss true false false = true ∧ causesLoss false false false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (participant «rabbi-chiyya-b-abba» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    ((inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 12).take 6 = ["ודסיירי", "נכסייהו", "בשבתא", "ודקבעי", "סעודתייהו", "בשבתא"]) ∧
    (causesLoss false true false = true ∧ causesLoss false false true = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeWaysHomeownersLoseProperty
