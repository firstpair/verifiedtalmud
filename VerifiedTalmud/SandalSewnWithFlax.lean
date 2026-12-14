import VerifiedTalmud.Catalog
/-! 102b:5–6. A sandal sewn with flax thread is invalid, whatever it is made of. The comparison to taḥash teaches the requirement of leather; a leather sandal not sewn with flax is valid. -/
namespace Talmud.SandalSewnWithFlax
open Catalog

def paragraph5 : List String := ["אמר", "רב", "יהודה", "אמר", "רב", "סנדל", "התפור", "בפשתן", "אין", "חולצין", "בו", "שנאמר", "(יחזקאל", "טז,", "י)", "ואנעלך", "תחש", "ואימא", "תחש", "אין", "מידי", "אחרינא", "לא", "נעל", "נעל", "ריבה"]
def paragraph6 : List String := ["אי", "נעל", "נעל", "ריבה", "אפי'", "כל", "מילי", "נמי", "אם", "כן", "תחש", "מאי", "אהני", "ליה"]

def words : List String := paragraph5 ++ paragraph6
abbrev validForHalitza (leather sewnWithFlax : Bool) := leather && !sewnWithFlax

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 0).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 3).take 3 = ["אמר", "רב", "סנדל"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 5).take 6 = ["סנדל", "התפור", "בפשתן", "אין", "חולצין", "בו"]) ∧
    (validForHalitza l true = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (l : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 34).take 6 = ["אם", "כן", "תחש", "מאי", "אהני", "ליה"]) ∧
    (validForHalitza l false = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.SandalSewnWithFlax
