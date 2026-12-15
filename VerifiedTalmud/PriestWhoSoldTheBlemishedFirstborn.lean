import VerifiedTalmud.Catalog
/-! 132b:1. The first flag says the firstborn came into the priest’s hands, the second that he sold it with its blemish. Rav Oshaya (rav-hoshaya, alias רב אושעיא) explains the mishna. Same flags. He sold it to an Israelite in its blemish, so the gifts belong to the buyer. -/
namespace Talmud.PriestWhoSoldTheBlemishedFirstborn
open Catalog

def words : List String := ["אמר", "רב", "אושעיא", "בבא", "לידי", "כהן", "ומכרו", "לישראל", "במומו:"]

abbrev noClaim (cameToPriest soldBlemished : Bool) : Bool := cameToPriest && soldBlemished

def inPassage (p : Person) : Bool :=
  if p = «rav-hoshaya» then decide ((words.drop 1).take 2 = ["רב", "אושעיא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-hoshaya» = true ∧
     (words.drop 3).take 3 = ["בבא", "לידי", "כהן"]) ∧
    (noClaim true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-hoshaya» = true ∧
     (words.drop 6).take 2 = ["ומכרו", "לישראל"]) ∧
    (noClaim c true = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.PriestWhoSoldTheBlemishedFirstborn
