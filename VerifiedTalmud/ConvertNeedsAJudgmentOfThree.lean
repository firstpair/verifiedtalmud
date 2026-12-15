import VerifiedTalmud.Catalog
/-! 46b:16–17. The first flag marks a court of three presiding, the second proof of the conversion. “Judgment” is written of the convert (Numbers 15:16), and judgment needs three, so without such a court there is no acceptance. The flags are as before. The baraita reads “with you” (Leviticus 19:33) as requiring that his status be established; a bare claim without proof is not accepted even before a court. -/
namespace Talmud.ConvertNeedsAJudgmentOfThree
open Catalog

def paragraph16 : List String := ["אמר", "רבי", "חייא", "בר", "אבא", "אמר", "רבי", "יוחנן", "גר", "צריך", "ג'", "משפט", "כתיב", "ביה"]
def paragraph17 : List String := ["ת\"ר", "מי", "שבא", "ואמר", "גר", "אני", "יכול", "נקבלנו", "ת\"ל", "אתך", "במוחזק", "לך", "בא", "ועדיו", "עמו", "מנין", "ת\"ל", "(ויקרא", "יט,", "לג)", "וכי", "יגור", "אתך", "גר", "בארצכם"]

def words : List String := paragraph16 ++ paragraph17
abbrev acceptedAsConvert (courtOfThree proof : Bool) : Bool := courtOfThree && proof

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 2).take 3 = ["חייא", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 7).take 1 = ["יוחנן"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 11).take 3 = ["משפט", "כתיב", "ביה"]) ∧
    (acceptedAsConvert false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 15).take 7 = ["מי", "שבא", "ואמר", "גר", "אני", "יכול", "נקבלנו"]) ∧
    (acceptedAsConvert c false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.ConvertNeedsAJudgmentOfThree
