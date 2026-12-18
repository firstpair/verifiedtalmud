import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 86a:10. A coin to this one and a coin to that one: two partners, one coin each, two coins. The flags mark that he paid each one and that he then reckoned the account with both together. Only with both did each partner know he had been paid, so no one would suspect him. -/
namespace Talmud.AbayePayingTwoPartners
open Catalog

def words : List String := ["אמר", "רבינא", "ומתא", "מחסיא", "אתרא", "דתבעי", "הוא", "אביי", "כדשקיל", "בישרא", "מתרי", "שותפי", "יהיב", "זוזא", "להאי", "וזוזא", "להאי", "והדר", "מקרב", "להו", "גבי", "הדדי", "ועביד", "חושבנא"]

abbrev coinsGiven (partners perPartner : Nat) : Nat := partners * perPartner
abbrev bothKnow (p : Person) (paidEach reckoned : Bool) : Bool := decide (p = «abaye») && paidEach && reckoned

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 7).take 1 = ["אביי"]) else
  false


def participant (p : Person) : Bool :=
  if p = «ravina-unspecified» then decide ((words.drop 0).take 2 = ["אמר", "רבינא"]) else
  false

theorem textualCase  :
    (participant «ravina-unspecified» = true) ∧
    ((inPassage «abaye» = true ∧
     (words.drop 12).take 5 = ["יהיב", "זוזא", "להאי", "וזוזא", "להאי"]) ∧
    (coinsGiven 2 1 = 2)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p r : Bool) :
    (participant «ravina-unspecified» = true) ∧
    ((inPassage «abaye» = true ∧
     (words.drop 17).take 7 = ["והדר", "מקרב", "להו", "גבי", "הדדי", "ועביד", "חושבנא"]) ∧
    (bothKnow «abaye» p r = true ↔ p = true ∧ r = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases p <;> cases r <;> decide

end Talmud.AbayePayingTwoPartners
