import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 5b:10–12. A beit haperas that has been trampled is pure. The first flag says it is a beit haperas, the second that it was trampled. The Hebrew writes רב יהודה בר אמי; the catalog entry rabbi-yehudah-b-ami is assumed to be he. Shmuel, quoted by Rav Yehuda, speaks of a field in which a grave was plowed; a field in which a grave was lost imparts impurity by tent. The first flag says a grave was plowed, the second that it was lost. -/
namespace Talmud.TrampledBeitHaPeras
open Catalog

def paragraph10 : List String := ["ובית", "הפרס", "מי", "מטמא", "באהל", "והאמר", "רב", "יהודה", "אמר", "שמואל", "מנפח", "אדם", "בית", "הפרס", "והולך"]
def paragraph11 : List String := ["ורב", "יהודה", "בר", "אמי", "משמיה", "דעולא", "אמר", "בית", "הפרס", "שנידש", "טהור"]
def paragraph12 : List String := ["אמר", "רב", "פפא", "לא", "קשיא", "כאן", "בשדה", "שאבד", "בה", "קבר", "כאן", "בשדה", "שנחרש", "בה", "קבר"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev pureField (perasField trampled : Bool) : Bool := perasField && trampled
abbrev mayBlowThrough (plowedGrave lostGrave : Bool) : Bool := plowedGrave && !lostGrave

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 5).take 3 = ["והאמר", "רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 7).take 3 = ["יהודה", "אמר", "שמואל"]) else
  if p = «rabbi-yehudah-b-ami» then decide ((words.drop 15).take 4 = ["ורב", "יהודה", "בר", "אמי"]) else
  if p = «ulla» then decide ((words.drop 19).take 2 = ["משמיה", "דעולא"]) else
  if p = «rav-pappa» then decide ((words.drop 26).take 3 = ["אמר", "רב", "פפא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yehudah-b-ami» = true ∧
     inPassage «ulla» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 22).take 4 = ["בית", "הפרס", "שנידש", "טהור"]) ∧
    (pureField true true = true ∧ pureField p false = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yehudah-b-ami» = true ∧
     inPassage «ulla» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 31).take 10 = ["כאן", "בשדה", "שאבד", "בה", "קבר", "כאן", "בשדה", "שנחרש", "בה", "קבר"]) ∧
    (mayBlowThrough true false = true ∧ mayBlowThrough p true = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TrampledBeitHaPeras
