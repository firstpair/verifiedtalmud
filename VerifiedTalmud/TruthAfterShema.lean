import VerifiedTalmud.Catalog
/-! 14b:8–10. The flag records whether the closing verse of the portion was said in the evening. The flags record the verse and the thanksgiving formula quoted in the answer. -/
namespace Talmud.TruthAfterShema
open Catalog

def paragraph8 : List String := ["חייא", "בר", "רב", "אמר", "אמר", "אני", "ה'", "אלהיכם", "צריך", "לומר", "אמת", "לא", "אמר", "אני", "ה'", "אלהיכם", "אינו", "צ\"ל", "אמת"]
def paragraph9 : List String := ["והא", "בעי", "לאדכורי", "יציאת", "מצרים"]
def paragraph10 : List String := ["דאמר", "הכי", "מודים", "אנחנו", "לך", "ה'", "אלהינו", "שהוצאתנו", "מארץ", "מצרים", "ופדיתנו", "מבית", "עבדים", "ועשית", "לנו", "נסים", "וגבורות", "על", "הים", "ושרנו", "לך:"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev needsTruth (saidVerse : Bool) := saidVerse
abbrev exodusMentioned (verse formula : Bool) := verse || formula

def inPassage (p : Person) : Bool :=
  if p = «rav-hiyya-b-rav» then decide ((words.drop 0).take 3 = ["חייא", "בר", "רב"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-hiyya-b-rav» = true ∧
     (words.drop 8).take 3 = ["צריך", "לומר", "אמת"] ∧
     (words.drop 11).take 3 = ["לא", "אמר", "אני"]) ∧
    (needsTruth s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (f : Bool) :
    (inPassage «rav-hiyya-b-rav» = true ∧
     (words.drop 19).take 5 = ["והא", "בעי", "לאדכורי", "יציאת", "מצרים"] ∧
     (words.drop 31).take 6 = ["שהוצאתנו", "מארץ", "מצרים", "ופדיתנו", "מבית", "עבדים"]) ∧
    (exodusMentioned false f = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.TruthAfterShema
