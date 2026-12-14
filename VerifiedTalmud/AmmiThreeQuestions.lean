import VerifiedTalmud.Catalog
/-! 20b:12–13. The three flags follow his three questions. Record Rabbi Abbahu’s version. The opposite version is transmitted by Rav Kahana, who is not modeled because several sages bear that name. -/
namespace Talmud.AmmiThreeQuestions
open Catalog

def paragraph12 : List String := ["שלחוה", "בי", "רבי", "אמי", "אמר", "וכי", "מה", "עשה", "לו", "ומה", "חסרו", "ומה", "הזיקו", "רבי", "חייא", "בר", "אבא", "אמר", "נתיישב", "בדבר", "הדר", "שלחוה", "קמיה", "דרבי", "חייא", "בר", "אבא", "אמר", "כוליה", "האי", "שלחו", "לי", "ואזלי", "אילו", "אשכחי", "בה", "טעמא", "לא", "שלחנא", "להו"]
def paragraph13 : List String := ["אתמר", "רב", "כהנא", "א\"ר", "יוחנן", "אינו", "צריך", "להעלות", "לו", "שכר", "רבי", "אבהו", "אמר", "רבי", "יוחנן", "צריך", "להעלות", "לו", "שכר"]

def words : List String := paragraph12 ++ paragraph13
abbrev owes (did lost harmed : Bool) := did || lost || harmed
abbrev report (p : Person) : Option Bool := if p = «rabbi-abahu» then some true else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 3).take 1 = ["אמי"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 14).take 3 = ["חייא", "בר", "אבא"]) else
  if p = «rabbi-abahu» then decide ((words.drop 51).take 1 = ["אבהו"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 44).take 1 = ["יוחנן"]) else
  false

theorem textualCase (a b c : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 5).take 8 = ["וכי", "מה", "עשה", "לו", "ומה", "חסרו", "ומה", "הזיקו"]) ∧
    (owes a b c = false ↔ a = false ∧ b = false ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> decide

theorem consequence  :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 50).take 9 = ["רבי", "אבהו", "אמר", "רבי", "יוחנן", "צריך", "להעלות", "לו", "שכר"]) ∧
    (report «rabbi-abahu» = some true ∧ report «rabbi-yochanan-b-napacha» = none ∧ report «rabbi-ammi» = none ∧ report «rabbi-chiyya-b-abba» = none) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AmmiThreeQuestions
