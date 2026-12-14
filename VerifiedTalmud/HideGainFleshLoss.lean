import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 33b:3–4. What improves the hide damages the flesh. Rav Mari’s, the one said in the West in the name of Ravina, and the decree of Rabbi Yose bar Avin. Ravina is not linked. -/
namespace Talmud.HideGainFleshLoss
open Catalog

def paragraph3 : List String := ["אמר", "רב", "מרי", "בריה", "דרב", "כהנא", "מה", "שמשביח", "בעור", "פגם", "בבשר", "במערבא", "משמיה", "דרבינא", "אמרי", "מפני", "שנראה", "כעובד", "עבודה", "בקדשים"]
def paragraph4 : List String := ["רבי", "יוסי", "בר", "אבין", "אומר", "גזירה", "שמא", "יגדל", "מהן", "עדרים", "עדרים:"]

def words : List String := paragraph3 ++ paragraph4
abbrev worthwhile (hideImproved fleshDamaged : Bool) := hideImproved && !fleshDamaged

def inPassage (p : Person) : Bool :=
  if p = «rav-mari-b-rav-kahana» then decide ((words.drop 2).take 4 = ["מרי", "בריה", "דרב", "כהנא"]) else
  if p = «rebbi-yose-b-rebbu-abun» then decide ((words.drop 21).take 3 = ["יוסי", "בר", "אבין"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-mari-b-rav-kahana» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 6).take 5 = ["מה", "שמשביח", "בעור", "פגם", "בבשר"]) ∧
    (worthwhile true f = true ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (m w y : Nat) :
    (inPassage «rav-mari-b-rav-kahana» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 25).take 5 = ["גזירה", "שמא", "יגדל", "מהן", "עדרים"]) ∧
    (m = 1 → w = 1 → y = 1 → m + w + y = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.HideGainFleshLoss
