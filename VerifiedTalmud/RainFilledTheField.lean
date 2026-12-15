import VerifiedTalmud.Catalog
/-! 76b:12–13. The flags mark that the employer inspected his field the evening before and that rain prevented the work. Where he inspected it, he owes the laborers nothing; the loss is theirs. If the employer had not inspected the field the evening before and rain prevented the work, the loss is his; without the rain there is no loss to bear. -/
namespace Talmud.RainFilledTheField
open Catalog

def paragraph12 : List String := ["לא", "קשיא", "הא", "דסיירא", "לארעיה", "מדאורתא", "הא", "דלא", "סיירא", "לארעיה", "מאורתא"]
def paragraph13 : List String := ["כי", "הא", "דאמר", "רבא", "האי", "מאן", "דאגר", "אגירי", "לרפקא", "ואתא", "מטרא", "ומלייה", "מיא", "אי", "סיירא", "לארעיה", "מאורתא"]

def words : List String := paragraph12 ++ paragraph13
abbrev employerBearsLoss (inspectedEvening rainPrevented : Bool) : Bool := rainPrevented && !inspectedEvening

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 13).take 2 = ["דאמר", "רבא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 2).take 4 = ["הא", "דסיירא", "לארעיה", "מדאורתא"]) ∧
    (employerBearsLoss true r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (i : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 15).take 7 = ["האי", "מאן", "דאגר", "אגירי", "לרפקא", "ואתא", "מטרא"]) ∧
    (employerBearsLoss false true = true ∧ employerBearsLoss i false = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.RainFilledTheField
