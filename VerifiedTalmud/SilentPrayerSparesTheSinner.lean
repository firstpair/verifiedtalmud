import VerifiedTalmud.Catalog
/-! 32b:13–14. The first flag marks a separate place for the offering, the second that the one bringing it has sinned. Rabbi Yohanan, in the name of Rabbi Shimon ben Yohai, says the verse slaughters the sin-offering where the burnt-offering is slaughtered so as not to shame sinners, and silent prayer was instituted for the same reason. The first flag marks that the blood is placed differently (sin-offering above the red line, burnt-offering below), the second that only the priest sees it. The Gemara answers that only the priest knows, so the sinner is not shamed before others. -/
namespace Talmud.SilentPrayerSparesTheSinner
open Catalog

def paragraph13 : List String := ["גופא", "א\"ר", "יוחנן", "משום", "רבי", "שמעון", "בן", "יוחי", "מפני", "מה", "תיקנו", "תפלה", "בלחש", "שלא", "לבייש", "את", "עוברי", "עבירה", "שהרי", "לא", "חלק", "הכתוב", "מקום", "בין", "חטאת", "לעולה"]
def paragraph14 : List String := ["ולא", "והא", "איכא", "דמים", "דם", "חטאת", "למעלה", "ודם", "עולה", "למטה", "התם", "כהן", "הוא", "דידע"]

def words : List String := paragraph13 ++ paragraph14
abbrev sinnerExposed (separatePlace sinner : Bool) := separatePlace && sinner
abbrev othersKnow (bloodDiffers onlyPriestSees : Bool) := bloodDiffers && !onlyPriestSees

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 1 = ["יוחנן"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 4).take 4 = ["רבי", "שמעון", "בן", "יוחי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 18).take 8 = ["שהרי", "לא", "חלק", "הכתוב", "מקום", "בין", "חטאת", "לעולה"]) ∧
    (sinnerExposed false s = false ∧ sinnerExposed true true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 30).take 10 = ["דם", "חטאת", "למעלה", "ודם", "עולה", "למטה", "התם", "כהן", "הוא", "דידע"]) ∧
    (othersKnow true true = false ∧ othersKnow true false = true ∧ othersKnow false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.SilentPrayerSparesTheSinner
