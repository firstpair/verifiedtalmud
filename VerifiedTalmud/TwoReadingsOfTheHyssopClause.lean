import VerifiedTalmud.Catalog
/-! 43a:13–14. Restrict to a woman and a minor with the other qualifications. True for the candidate denotes the woman. Hold the minor’s understanding fixed. Assistance is distinct from personal performance. This comparison leaves the different stages separate. -/
namespace Talmud.TwoReadingsOfTheHyssopClause
open Catalog

def paragraph13 : List String := ["ולקח", "אזוב", "וטבל", "במים", "איש", "טהור", "לרבנן", "איש", "ולא", "אשה", "טהור", "להכשיר", "את", "הקטן", "ולר'", "יהודה", "איש", "ולא", "קטן", "טהור", "להכשיר", "את", "האשה"]
def paragraph14 : List String := ["מיתיבי", "הכל", "כשרין", "להזות", "חוץ", "מטומטום", "ואנדרוגינוס", "ואשה", "וקטן", "(שיש)", "בו", "דעת", "אשה", "מסייעתו", "ומזה"]

def words : List String := paragraph13 ++ paragraph14
abbrev dip (yehuda woman : Bool) := yehuda == woman
abbrev sprinkle (woman understands : Bool) := !woman && understands

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 14).take 2 = ["ולר'", "יהודה"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 7).take 7 = ["איש", "ולא", "אשה", "טהור", "להכשיר", "את", "הקטן"] ∧
     (words.drop 14).take 9 = ["ולר'", "יהודה", "איש", "ולא", "קטן", "טהור", "להכשיר", "את", "האשה"]) ∧
    (dip true w = !dip false w ∧ dip true w = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 30).take 8 = ["ואשה", "וקטן", "(שיש)", "בו", "דעת", "אשה", "מסייעתו", "ומזה"]) ∧
    (sprinkle w true = dip false w ∧ sprinkle w true ≠ dip true w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.TwoReadingsOfTheHyssopClause
