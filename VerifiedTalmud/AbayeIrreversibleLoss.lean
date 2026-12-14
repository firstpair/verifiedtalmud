import VerifiedTalmud.Catalog
/-! 94a:23–24. The flag records that the deterioration can be reversed. Record the chain as introduced. The content of the version follows in the next paragraph. -/
namespace Talmud.AbayeIrreversibleLoss
open Catalog

def paragraph23 : List String := ["אלא", "לאביי", "דאמר", "כי", "קאמר", "רשב\"א", "בהכחשה", "דלא", "הדר", "קאמר", "מאי", "איכא", "למימר"]
def paragraph24 : List String := ["אביי", "מתני", "הכי", "אמר", "רב", "יהודה", "אמר", "שמואל"]

def words : List String := paragraph23 ++ paragraph24
abbrev covered (reversible : Bool) := !reversible
abbrev src (p : Person) : Option Person := if p = «abaye» then some «rav-yehudah-b-yechezkel» else if p = «rav-yehudah-b-yechezkel» then some «shmuel-(amora)» else none

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 2 = ["אלא", "לאביי"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 17).take 2 = ["רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 19).take 2 = ["אמר", "שמואל"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 6).take 4 = ["בהכחשה", "דלא", "הדר", "קאמר"]) ∧
    (covered r = true ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 13).take 8 = ["אביי", "מתני", "הכי", "אמר", "רב", "יהודה", "אמר", "שמואל"]) ∧
    (src «abaye» = some «rav-yehudah-b-yechezkel» ∧ src «rav-yehudah-b-yechezkel» = some «shmuel-(amora)») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AbayeIrreversibleLoss
