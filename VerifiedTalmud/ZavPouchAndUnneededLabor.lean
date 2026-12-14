import VerifiedTalmud.Catalog
/-! 12a:2–3. The flags say the water is in the bowl and that it splashed or overflowed out of it. Only water remaining in the bowl is “placed.” The first flag says the tanna follows Rabbi Yehuda; the second that the labor is needed for its own sake. Here it is not, so the zav is liable only on Rabbi Yehuda’s view and exempt on Rabbi Shimon’s. -/
namespace Talmud.ZavPouchAndUnneededLabor
open Catalog

def paragraph2 : List String := ["הא", "לא", "דמיא", "אלא", "לסיפא", "עריבה", "שירד", "דלף", "לתוכה", "מים", "הניתזין", "והנצפין", "אינן", "בכי", "יותן", "ושבתוכה", "הרי", "זה", "בכי", "יותן"]
def paragraph3 : List String := ["אלא", "אביי", "ורבא", "דאמרי", "תרווייהו", "ל\"ק", "הא", "ר'", "יהודה", "והא", "ר'", "שמעון"]

def words : List String := paragraph2 ++ paragraph3
abbrev underKiYutan (inBowl splashed : Bool) : Bool := inBowl && !splashed
abbrev zavLiable (followsYehudah neededForItself : Bool) : Bool := followsYehudah || neededForItself

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 20).take 3 = ["אלא", "אביי", "ורבא"]) else
  if p = «rava» then decide ((words.drop 22).take 2 = ["ורבא", "דאמרי"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 26).take 3 = ["הא", "ר'", "יהודה"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 29).take 3 = ["והא", "ר'", "שמעון"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 9).take 11 = ["מים", "הניתזין", "והנצפין", "אינן", "בכי", "יותן", "ושבתוכה", "הרי", "זה", "בכי", "יותן"]) ∧
    (underKiYutan b true = false ∧ underKiYutan true false = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (y : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 26).take 6 = ["הא", "ר'", "יהודה", "והא", "ר'", "שמעון"]) ∧
    (zavLiable y false = y) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.ZavPouchAndUnneededLabor
