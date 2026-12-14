import VerifiedTalmud.Catalog
/-! 84a:7–9. The verse joins the bird to the undomesticated animal, which is never consecrated. The Gemara rejects a distinction between doves and other birds. -/
namespace Talmud.CoveringBloodOfBirds
open Catalog

def paragraph7 : List String := ["מר", "בר", "רב", "אשי", "אמר", "אמר", "קרא", "(ויקרא", "יז,", "יג)", "חיה", "או", "עוף", "מה", "חיה", "אינה", "קדש", "אף", "עוף", "אינו", "קדש"]
def paragraph8 : List String := ["אי", "מה", "חיה", "שאין", "במינו", "קדש", "אף", "עוף", "שאין", "במינו", "קדש", "אוציא", "תורין", "ובני", "יונה", "שיש", "במינן", "קדש"]
def paragraph9 : List String := ["לא", "כחיה", "מה", "חיה", "לא", "חלקת", "בה", "אף", "עוף", "לא", "תחלוק", "בו"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev mustCover (consecrated speciesHasOfferings : Bool) := !consecrated

def inPassage (p : Person) : Bool :=
  if p = «mar-b-rav-ashi» then decide ((words.drop 0).take 4 = ["מר", "בר", "רב", "אשי"]) else
  false

theorem textualCase (c s : Bool) :
    (inPassage «mar-b-rav-ashi» = true ∧
     (words.drop 13).take 8 = ["מה", "חיה", "אינה", "קדש", "אף", "עוף", "אינו", "קדש"]) ∧
    (mustCover c s = true ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases s <;> decide

theorem consequence (c a b : Bool) :
    (inPassage «mar-b-rav-ashi» = true ∧
     (words.drop 41).take 10 = ["מה", "חיה", "לא", "חלקת", "בה", "אף", "עוף", "לא", "תחלוק", "בו"]) ∧
    (mustCover c a = mustCover c b) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases a <;> cases b <;> decide

end Talmud.CoveringBloodOfBirds
