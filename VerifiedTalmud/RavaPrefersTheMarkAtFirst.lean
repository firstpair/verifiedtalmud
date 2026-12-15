import VerifiedTalmud.Catalog
/-! 95b:20. The flags mark that the meat bears a mark and that the rule for lost items is the model. At first Rava held a mark better than visual recognition, reasoning from lost property; the view holds only with both. The flags mark that the claimant gives a mark and that the found item matches it. A lost item is returned by a mark only when both hold. -/
namespace Talmud.RavaPrefersTheMarkAtFirst
open Catalog

def words : List String := ["אמר", "רבא", "מרישא", "הוה", "אמינא", "סימנא", "עדיף", "מטביעות", "עינא", "דהא", "מהדרינן", "אבידתא", "בסימנא"]

abbrev markPreferred (hasMark lostItemRule : Bool) : Bool := hasMark && lostItemRule
abbrev returnedByMark (ownerGivesMark itemMatches : Bool) : Bool := ownerGivesMark && itemMatches

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase (m l : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 5).take 4 = ["סימנא", "עדיף", "מטביעות", "עינא"]) ∧
    (markPreferred m l = true ↔ m = true ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases l <;> decide

theorem consequence (g m : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 9).take 4 = ["דהא", "מהדרינן", "אבידתא", "בסימנא"]) ∧
    (returnedByMark g m = true ↔ g = true ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases m <;> decide

end Talmud.RavaPrefersTheMarkAtFirst
