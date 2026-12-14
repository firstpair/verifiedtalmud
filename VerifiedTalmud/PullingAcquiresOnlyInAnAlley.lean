import VerifiedTalmud.Catalog
/-! 84b:11–12. The first flag says the act is lifting (otherwise pulling), the second that it takes place in an alleyway or a jointly owned courtyard. Lifting acquires everywhere; pulling only there. Pulling in the public domain does not acquire, so the mishna must mean pulling from the public domain into an alleyway. -/
namespace Talmud.PullingAcquiresOnlyInAnAlley
open Catalog

def paragraph11 : List String := ["תא", "שמע", "מדד", "ולא", "משך", "לא", "קנה", "מאי", "לאו", "בסימטא", "לא", "ברשות", "הרבים", "אי", "הכי", "אימא", "רישא", "משך", "ולא", "מדד", "קנה", "משיכה", "ברשות", "הרבים", "מי", "קניא"]
def paragraph12 : List String := ["והא", "אביי", "ורבא", "דאמרי", "תרוייהו", "מסירה", "קונה", "ברשות", "הרבים", "ובחצר", "שאינה", "של", "שניהן", "משיכה", "קונה", "בסימטא", "ובחצר", "שהיא", "של", "שניהן", "והגבהה", "קונה", "בכל", "מקום"]

def words : List String := paragraph11 ++ paragraph12
abbrev acquires (lifting inAlley : Bool) : Bool := lifting || inAlley

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 26).take 4 = ["והא", "אביי", "ורבא", "דאמרי"]) else
  if p = «rava» then decide ((words.drop 26).take 4 = ["והא", "אביי", "ורבא", "דאמרי"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 39).take 11 = ["משיכה", "קונה", "בסימטא", "ובחצר", "שהיא", "של", "שניהן", "והגבהה", "קונה", "בכל", "מקום"]) ∧
    (acquires true a = true ∧ acquires false true = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (x : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 21).take 5 = ["משיכה", "ברשות", "הרבים", "מי", "קניא"]) ∧
    (acquires false false = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.PullingAcquiresOnlyInAnAlley
