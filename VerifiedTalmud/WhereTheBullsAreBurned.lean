import VerifiedTalmud.Catalog
/-! 106a:2–4. Count the camp of the Divine Presence, the Levite camp and the Israelite camp as one each. Abaye suggests that the dispute is only about the slope. The flags record that reading and the requirement of ashes. Rabbi Eliezer ben Yaakov has a namesake and is not linked. -/
namespace Talmud.WhereTheBullsAreBurned
open Catalog

def paragraph2 : List String := ["אלא", "לרבנן", "היכא", "שריף", "להו", "כדתניא", "היכן", "נשרפין", "לצפון", "ירושלים", "חוץ", "לשלש", "מחנות", "רבי", "יוסי", "הגלילי", "אומר", "אבית", "הדשן", "נשרפין"]
def paragraph3 : List String := ["אמר", "רבא", "מאן", "תנא", "דפליג", "עליה", "דר'", "יוסי", "הגלילי", "ר'", "אליעזר", "בן", "יעקב", "היא", "דתניא", "(ויקרא", "ד,", "יב)", "על", "שפך", "הדשן", "ישרף", "שיהא", "שם", "דשן", "(שיקדים", "לשם", "דשן)", "ר'", "אליעזר", "בן", "יעקב", "אומר", "שיהא", "מקומו", "משופך"]
def paragraph4 : List String := ["אמר", "ליה", "אביי", "דילמא", "במקומו", "משופך", "פליגי"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev sameSite (disputeOnlyAboutSlope ashesRequired : Bool) := disputeOnlyAboutSlope && ashesRequired

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 13).take 6 = ["רבי", "יוסי", "הגלילי", "אומר", "אבית", "הדשן"]) else
  if p = «rava» then decide ((words.drop 20).take 4 = ["אמר", "רבא", "מאן", "תנא"]) else
  if p = «abaye» then decide ((words.drop 56).take 3 = ["אמר", "ליה", "אביי"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 8).take 5 = ["לצפון", "ירושלים", "חוץ", "לשלש", "מחנות"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (d a : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 59).take 4 = ["דילמא", "במקומו", "משופך", "פליגי"]) ∧
    (sameSite d a = true ↔ d = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases a <;> decide

end Talmud.WhereTheBullsAreBurned
