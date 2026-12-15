import VerifiedTalmud.Catalog
/-! 15b:1–3. Perhaps it is Rabbi Yehuda, who disallows the reading only at the outset, so after the fact it is valid. The first flag is that the reader is deaf; the second that Rabbi Yehuda’s view governs. The mishna lists the deaf-mute with the imbecile and the minor, whose reading is invalid even after the fact; if the deaf-mute is like them, his is invalid too. The first flag is that the deaf-mute is treated like them; the second that their reading is valid. -/
namespace Talmud.DeafMuteLikeImbecileAndMinor
open Catalog

def paragraph1 : List String := ["דילמא", "רבי", "יהודה", "היא", "ולכתחלה", "הוא", "דלא", "הא", "דיעבד", "שפיר", "דמי"]
def paragraph2 : List String := ["לא", "ס\"ד", "דקתני", "חרש", "דומיא", "דשוטה", "וקטן", "מה", "שוטה", "וקטן", "דיעבד", "נמי", "לא", "אף", "חרש", "דיעבד", "נמי", "לא"]
def paragraph3 : List String := ["ודילמא", "הא", "כדאיתא", "והא", "כדאיתא"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev validAfterFact (deaf yehudaView : Bool) : Bool := !deaf || yehudaView
abbrev deafValid (likeImbecile imbecileValid : Bool) : Bool := if likeImbecile then imbecileValid else true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 1).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 4 = ["דילמא", "רבי", "יהודה", "היא"]) ∧
    (validAfterFact true true = true ∧ validAfterFact false y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (v : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 18).take 6 = ["מה", "שוטה", "וקטן", "דיעבד", "נמי", "לא"]) ∧
    (deafValid true false = false ∧ deafValid false v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.DeafMuteLikeImbecileAndMinor
