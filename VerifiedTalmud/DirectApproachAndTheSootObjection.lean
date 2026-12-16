import VerifiedTalmud.Catalog
/-! 52a:1–2. His comparison to prayer without an intermediary removes the specific objection to directness. Here the other concern is held absent. The route by the wall poses a distinct risk of blackening garments. With that risk present, avoiding directness does not suffice. -/
namespace Talmud.DirectApproachAndTheSootObjection
open Catalog

def paragraph1 : List String := ["למיעל", "להדיא", "ורבי", "יוסי", "אמר", "לך", "חביבין", "ישראל", "שלא", "הצריכן", "הכתוב", "לשליח"]
def paragraph2 : List String := ["ור'", "יהודה", "נמי", "ניעול", "בין", "מנורה", "לכותל", "משחרי", "מאניה"]

def words : List String := paragraph1 ++ paragraph2
abbrev route126 (directAllowed direct soot : Bool) := (directAllowed || !direct) && !soot

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 2).take 2 = ["ורבי", "יוסי"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 12).take 2 = ["ור'", "יהודה"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 2).take 10 = ["ורבי", "יוסי", "אמר", "לך", "חביבין", "ישראל", "שלא", "הצריכן", "הכתוב", "לשליח"]) ∧
    (route126 true d false = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 12).take 9 = ["ור'", "יהודה", "נמי", "ניעול", "בין", "מנורה", "לכותל", "משחרי", "מאניה"]) ∧
    (route126 a false true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.DirectApproachAndTheSootObjection
