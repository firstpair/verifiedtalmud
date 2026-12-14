import VerifiedTalmud.Catalog
/-! 10b:1–3. The days of Sukkot differ in their offerings and those of Passover do not. Shabbat has its own offerings but is not called an appointed time; the New Moon is called one but is not sanctified by a ban on labor. -/
namespace Talmud.WhenHallelIsRecited
open Catalog

def paragraph1 : List String := ["כל", "יומא", "דחג", "חלוקין", "בקרבנותיהן", "דפסח", "אין", "חלוקין", "בקרבנותיהן"]
def paragraph2 : List String := ["שבת", "דחלוקה", "בקרבנותיה", "לימא", "לא", "איקרי", "מועד"]
def paragraph3 : List String := ["ראש", "חודש", "דאיקרי", "מועד", "לימא", "לא", "איקדיש", "בעשיית", "מלאכה", "דכתיב", "(ישעיהו", "ל,", "כט)", "השיר", "יהיה", "לכם", "כליל", "התקדש", "חג", "לילה", "המקודש", "לחג", "טעון", "שירה", "ושאין", "מקודש", "לחג", "אין", "טעון", "שירה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev hallel (appointedDay sanctifiedFromLabor distinctOfferings : Bool) := appointedDay && sanctifiedFromLabor && distinctOfferings

theorem textualCase (d : Bool) :
    ((words.drop 0).take 9 = ["כל", "יומא", "דחג", "חלוקין", "בקרבנותיהן", "דפסח", "אין", "חלוקין", "בקרבנותיהן"]) ∧
    (hallel true true d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (a s : Bool) :
    ((words.drop 13).take 3 = ["לא", "איקרי", "מועד"] ∧
     (words.drop 21).take 4 = ["לא", "איקדיש", "בעשיית", "מלאכה"]) ∧
    (hallel false true true = false ∧ hallel true false true = false ∧ (hallel a s true = true ↔ a = true ∧ s = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases s <;> decide

end Talmud.WhenHallelIsRecited
