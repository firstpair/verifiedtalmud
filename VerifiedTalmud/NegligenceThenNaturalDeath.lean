import VerifiedTalmud.Catalog
/-! 36b:4. The first flag selects Abaye’s report of Rabba, the second says the bailee was negligent. On Abaye’s report he is liable. Rava reports that he is exempt, negligent or not. -/
namespace Talmud.NegligenceThenNaturalDeath
open Catalog

def words : List String := ["אתמר", "פשע", "בה", "ויצאת", "לאגם", "ומתה", "כדרכה", "אביי", "משמיה", "דרבה", "אמר", "חייב", "רבא", "משמיה", "דרבה", "אמר", "פטור"]

abbrev liable (abayeReport negligent : Bool) : Bool := abayeReport && negligent

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 7).take 1 = ["אביי"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 8).take 2 = ["משמיה", "דרבה"]) else
  if p = «rava» then decide ((words.drop 12).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rava» = true ∧
     (words.drop 7).take 5 = ["אביי", "משמיה", "דרבה", "אמר", "חייב"]) ∧
    (liable true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rava» = true ∧
     (words.drop 12).take 5 = ["רבא", "משמיה", "דרבה", "אמר", "פטור"]) ∧
    (liable false n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.NegligenceThenNaturalDeath
