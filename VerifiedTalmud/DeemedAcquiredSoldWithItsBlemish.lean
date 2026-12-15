import VerifiedTalmud.Catalog
/-! 18a:11. The flags mark that the priest is deemed to have acquired the animal and that it is deemed sold to an Israelite with its blemish. Rabbi Yosei of the mishna is taken as the Tanna Rabbi Yose ben Ḥalafta. Same flags. It is as if the priest received it and sold it to an Israelite with its blemish, so the owner is exempt when both hold. -/
namespace Talmud.DeemedAcquiredSoldWithItsBlemish
open Catalog

def words : List String := ["ור'", "יוסי", "מאי", "טעמא", "אמר", "רבא", "עשו", "שאינו", "זוכה", "כזוכה", "ואע\"ג", "דלא", "מטא", "לידיה", "כמאן", "דמטא", "לידיה", "וזבניה", "לישראל", "במומיה"]

abbrev exempt (deemedAcquired soldBlemished : Bool) : Bool := deemedAcquired && soldBlemished

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 1).take 1 = ["יוסי"]) else
  if p = «rava» then decide ((words.drop 5).take 1 = ["רבא"]) else
  false

theorem textualCase (d s : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rava» = true ∧
     (words.drop 6).take 4 = ["עשו", "שאינו", "זוכה", "כזוכה"]) ∧
    (exempt d s = true → d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases s <;> decide

theorem consequence (d s : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rava» = true ∧
     (words.drop 17).take 3 = ["וזבניה", "לישראל", "במומיה"]) ∧
    (exempt d s = true ↔ d = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases s <;> decide

end Talmud.DeemedAcquiredSoldWithItsBlemish
