import VerifiedTalmud.Catalog
/-! 17a:8–9. Only the direction of the heart decides; the first flag has no effect. To be beloved above and pleasant below, both together. -/
namespace Talmud.MuchOrLittleTowardHeaven
open Catalog

def paragraph8 : List String := ["מרגלא", "בפומייהו", "דרבנן", "דיבנה", "אני", "בריה", "וחברי", "בריה", "אני", "מלאכתי", "בעיר", "והוא", "מלאכתו", "בשדה", "אני", "משכים", "למלאכתי", "והוא", "משכים", "למלאכתו", "כשם", "שהוא", "אינו", "מתגדר", "במלאכתי", "כך", "אני", "איני", "מתגדר", "במלאכתו", "ושמא", "תאמר", "אני", "מרבה", "והוא", "ממעיט", "שנינו", "אחד", "המרבה", "ואחד", "הממעיט", "ובלבד", "שיכוין", "לבו", "לשמים."]
def paragraph9 : List String := ["מרגלא", "בפומיה", "דאביי", "לעולם", "יהא", "אדם", "ערום", "ביראה", "(משלי", "טו,", "א)", "מענה", "רך", "משיב", "חמה", "ומרבה", "שלום", "עם", "אחיו", "ועם", "קרוביו", "ועם", "כל", "אדם", "ואפילו", "עם", "נכרי", "בשוק", "כדי", "שיהא", "אהוב", "למעלה", "ונחמד", "למטה", "ויהא", "מקובל", "על", "הבריות"]

def words : List String := paragraph8 ++ paragraph9
abbrev counted (doesMuch heartToHeaven : Bool) := heartToHeaven
abbrev wellRegarded (above below : Bool) := above && below

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 47).take 1 = ["דאביי"]) else
  false

theorem textualCase (m h : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 37).take 8 = ["אחד", "המרבה", "ואחד", "הממעיט", "ובלבד", "שיכוין", "לבו", "לשמים."]) ∧
    (counted true h = counted false h ∧ (counted m h = true ↔ h = true)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases h <;> decide

theorem consequence (a b : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 75).take 4 = ["אהוב", "למעלה", "ונחמד", "למטה"]) ∧
    (wellRegarded a b = true ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.MuchOrLittleTowardHeaven
