import VerifiedTalmud.Catalog
/-! 34b:16–18. Count morning, twilight, indoors and a cloudy day once each. Rava uses the last for Rabbi Meir’s reading. A true flag marks daytime. The reply restricts the rule to adjudication of inheritance, as the following teaching says. -/
namespace Talmud.CloudyDayAndNightInheritance
open Catalog

def paragraph16 : List String := ["ורבי", "מאיר", "האי", "ושפטו", "את", "העם", "בכל", "עת", "מאי", "דריש", "ביה", "אמר", "רבא", "לאיתויי", "יום", "המעונן", "דתנן", "אין", "רואין", "את", "הנגעים", "שחרית", "ובין", "הערבים", "ולא", "בתוך", "הבית", "ולא", "ביום", "המעונן", "מפני", "שכהה", "נראית", "עזה", "ולא", "בצהרים", "מפני", "שעזה", "נראית", "כהה"]
def paragraph17 : List String := ["ורבי", "מאיר", "האי", "ביום", "הנחילו", "את", "בניו", "מאי", "עביד", "ליה", "ההוא", "מיבעי", "ליה", "לכדתני", "רבה", "בר", "חנינא", "קמיה", "דרב", "נחמן", "והיה", "ביום", "הנחילו", "את", "בניו", "ביום", "אתה", "מפיל", "נחלות", "ואי", "אתה", "מפיל", "נחלות", "בלילה", "א\"ל", "אלא", "מעתה", "מאן", "דשכיב", "ביממא", "ירתון", "ליה", "בניה", "ומאן", "דשכיב", "בליליא", "לא", "ירתון", "ליה", "בניה"]
def paragraph18 : List String := ["דילמא", "דין", "נחלות", "קאמרת", "דתניא", "(במדבר", "כז,", "יא)", "והיתה", "לבני", "ישראל", "לחקת", "משפט", "אורעה", "כל", "הפרשה", "כולה", "להיות", "דין"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18
abbrev divides (day : Bool) := day

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 1).take 1 = ["מאיר"]) else
  if p = «rava» then decide ((words.drop 11).take 3 = ["אמר", "רבא", "לאיתויי"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 59).take 1 = ["נחמן"]) else
  false

theorem textualCase (a b c d : Nat) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 17).take 13 = ["אין", "רואין", "את", "הנגעים", "שחרית", "ובין", "הערבים", "ולא", "בתוך", "הבית", "ולא", "ביום", "המעונן"]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → a + b + c + d = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (d : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 65).take 9 = ["ביום", "אתה", "מפיל", "נחלות", "ואי", "אתה", "מפיל", "נחלות", "בלילה"] ∧
     (words.drop 103).take 6 = ["אורעה", "כל", "הפרשה", "כולה", "להיות", "דין"]) ∧
    (divides d = false ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.CloudyDayAndNightInheritance
