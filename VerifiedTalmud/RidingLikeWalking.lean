import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 33b:9–11. The flag records whether the impure person is seated under the tree. The model treats riding as movement whatever the posture. -/
namespace Talmud.RidingLikeWalking
open Catalog

def paragraph9 : List String := ["איבעיא", "להו", "רכוב", "כמהלך", "דמי", "או", "לא", "אמר", "אביי", "ת\"ש", "טמא", "יושב", "תחת", "האילן", "וטהור", "עומד", "טמא"]
def paragraph10 : List String := ["טמא", "עומד", "תחת", "האילן", "וטהור", "יושב", "טהור", "ואם", "ישב", "הטמא", "הטהור", "טמא"]
def paragraph11 : List String := ["וכן", "באבן", "המנוגעת", "ואמר", "רב", "נחמן", "בר", "כהן", "זאת", "אומרת", "רכוב", "כמהלך", "דמי", "ש\"מ"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev defiled (impureSits : Bool) := impureSits
abbrev stationary (riding sitting : Bool) := sitting && !riding

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-kohen» then decide ((words.drop 34).take 3 = ["נחמן", "בר", "כהן"]) else
  if p = «abaye» then decide ((words.drop 7).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-nahman-b-kohen» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 10).take 7 = ["טמא", "יושב", "תחת", "האילן", "וטהור", "עומד", "טמא"] ∧
     (words.drop 17).take 7 = ["טמא", "עומד", "תחת", "האילן", "וטהור", "יושב", "טהור"]) ∧
    (defiled s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-nahman-b-kohen» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 37).take 5 = ["זאת", "אומרת", "רכוב", "כמהלך", "דמי"]) ∧
    (stationary true s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.RidingLikeWalking
