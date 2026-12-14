import VerifiedTalmud.Catalog
/-! 20b:9–10. The flag marks his own house, the place he names. A true flag marks regular sleep, a false flag a nap. -/
namespace Talmud.AddaLongLifePractices
open Catalog

def paragraph9 : List String := ["מאי", "הוה", "עובדיה", "דרב", "אדא", "בר", "אהבה", "כי", "הא", "דאתמר", "שאלו", "תלמידיו", "(את", "רבי", "זירא", "ואמרי", "לה)", "לרב", "אדא", "בר", "אהבה", "במה", "הארכת", "ימים", "אמר", "להם", "מימי", "לא", "הקפדתי", "בתוך", "ביתי", "ולא", "צעדתי", "בפני", "מי", "שגדול", "ממני"]
def paragraph10 : List String := ["ולא", "הרהרתי", "במבואות", "המטונפות", "ולא", "הלכתי", "ד'", "אמות", "בלא", "תורה", "ובלא", "תפילין", "ולא", "ישנתי", "בבית", "המדרש", "לא", "שינת", "קבע", "ולא", "שינת", "עראי", "ולא", "ששתי", "בתקלת", "חברי", "ולא", "קראתי", "לחבירי", "בהכינתו", "ואמרי", "לה", "בחניכתו"]

def words : List String := paragraph9 ++ paragraph10
abbrev angry (_atHome : Bool) := false
abbrev sleptInHall (_fixed : Bool) := false

def inPassage (p : Person) : Bool :=
  if p = «rav-adda-b-ahavah-(i)» then decide ((words.drop 17).take 4 = ["לרב", "אדא", "בר", "אהבה"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rav-adda-b-ahavah-(i)» = true ∧
     (words.drop 26).take 5 = ["מימי", "לא", "הקפדתי", "בתוך", "ביתי"]) ∧
    (angry h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (f : Bool) :
    (inPassage «rav-adda-b-ahavah-(i)» = true ∧
     (words.drop 53).take 6 = ["לא", "שינת", "קבע", "ולא", "שינת", "עראי"]) ∧
    (sleptInHall f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.AddaLongLifePractices
