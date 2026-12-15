import VerifiedTalmud.Catalog
/-! 14a:12–13. The first flag marks knowing how to intercalate years, the second how to fix months. The counselor knows both. The flags mark Rabbi Elazar’s reading, youth, and emptiness of mitzvot. For him the “children” are people empty of mitzvot, whatever their age. This is the amora Rabbi Elazar ben Pedat. -/
namespace Talmud.CounselorAndChildrenPrinces
open Catalog

def paragraph12 : List String := ["יועץ", "שיודע", "לעבר", "שנים", "ולקבוע", "חדשים", "וחכם", "זה", "תלמיד", "המחכים", "את", "רבותיו", "חרשים", "בשעה", "שפותח", "בדברי", "תורה", "הכל", "נעשין", "כחרשין", "ונבון", "זה", "המבין", "דבר", "מתוך", "דבר", "לחש", "זה", "שראוי", "למסור", "לו", "דברי", "תורה", "שניתנה", "בלחש"]
def paragraph13 : List String := ["ונתתי", "נערים", "שריהם", "מאי", "ונתתי", "נערים", "שריהם", "א\"ר", "אלעזר", "אלו", "בני", "אדם", "שמנוערין", "מן", "המצות"]

def words : List String := paragraph12 ++ paragraph13
abbrev counselor (intercalateYears fixMonths : Bool) : Bool := intercalateYears && fixMonths
abbrev childrenPrinces (elazarReading young emptyOfMitzvot : Bool) : Bool := if elazarReading then emptyOfMitzvot else young

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 42).take 2 = ["א\"ר", "אלעזר"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 0).take 6 = ["יועץ", "שיודע", "לעבר", "שנים", "ולקבוע", "חדשים"]) ∧
    (counselor true true = true ∧ counselor i false = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (y : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 44).take 6 = ["אלו", "בני", "אדם", "שמנוערין", "מן", "המצות"]) ∧
    (childrenPrinces true y true = true ∧ childrenPrinces true true false = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.CounselorAndChildrenPrinces
