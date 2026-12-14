import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 24a:27–29. What is gained on the hide is lost on the meat, so the total is no higher. The first flag marks the risk that he will keep the animals until a buyer for the hide is found and so raise flocks of them, the second flaying from the feet. -/
namespace Talmud.HideGainedMeatLost
open Catalog

def paragraph27 : List String := ["אמר", "רב", "מרי", "בריה", "דרב", "כהנא", "מה", "שמשביח", "בעור", "פוגם", "בבשר"]
def paragraph28 : List String := ["(אמרי)", "במערבא", "משמיה", "דרבי", "אבין", "מפני", "שנראה", "כעובד", "עבודה", "בקדשים"]
def paragraph29 : List String := ["רבי", "יוסי", "בר", "אבין", "אמר", "גזירה", "שמא", "יגדל", "מהם", "עדרים", "עדרים"]

def words : List String := paragraph27 ++ paragraph28 ++ paragraph29
abbrev forbidden (delayRisk fromTheFeet : Bool) := delayRisk && fromTheFeet

def inPassage (p : Person) : Bool :=
  if p = «rav-mari-b-rav-kahana» then decide ((words.drop 1).take 5 = ["רב", "מרי", "בריה", "דרב", "כהנא"]) else
  if p = «rebbi-yose-b-rebbu-abun» then decide ((words.drop 21).take 4 = ["רבי", "יוסי", "בר", "אבין"]) else
  false

theorem textualCase (g l p : Nat) :
    (inPassage «rav-mari-b-rav-kahana» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 6).take 5 = ["מה", "שמשביח", "בעור", "פוגם", "בבשר"]) ∧
    (g ≤ l → p + g - l ≤ p) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (f : Bool) :
    (inPassage «rav-mari-b-rav-kahana» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 26).take 6 = ["גזירה", "שמא", "יגדל", "מהם", "עדרים", "עדרים"]) ∧
    (forbidden true f = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.HideGainedMeatLost
