import VerifiedTalmud.Catalog
/-! 73b:5–6. It is a waiver by the givers. A true flag here marks a free waiver. A true flag marks the one who pays the land tax. -/
namespace Talmud.LandPledgedForTax
open Catalog

def paragraph5 : List String := ["רבינא", "הוה", "יהיב", "זוזי", "לבני", "אקרא", "דשנוותא", "ושפכי", "ליה", "טפי", "כופיתא", "אתא", "לקמיה", "דרב", "אשי", "אמר", "ליה", "מי", "שרי", "אמר", "ליה", "אין", "אחולי", "הוא", "דקא", "מחלי", "גבך"]
def paragraph6 : List String := ["אמר", "ליה", "הא", "ארעא", "לאו", "דידהו", "היא", "אמר", "ליה", "ארעא", "לטסקא", "משעבדא", "ומלכא", "אמר", "מאן", "דיהיב", "טסקא", "ליכול", "ארעא"]

def words : List String := paragraph5 ++ paragraph6
abbrev mayUse (paysTax : Bool) := paysTax

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 0).take 2 = ["רבינא", "הוה"]) else
  if p = «rav-ashi» then decide ((words.drop 13).take 2 = ["דרב", "אשי"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 22).take 5 = ["אחולי", "הוא", "דקא", "מחלי", "גבך"]) ∧
    (mayUse w = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (a b : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 36).take 3 = ["ארעא", "לטסקא", "משעבדא"] ∧
     (words.drop 41).take 5 = ["מאן", "דיהיב", "טסקא", "ליכול", "ארעא"]) ∧
    (mayUse a = mayUse b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.LandPledgedForTax
