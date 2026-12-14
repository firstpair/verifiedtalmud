import VerifiedTalmud.Catalog
/-! 61a:4–6. The number is the size of the gallery in cubits, the flag a structure with a use of its own. A gallery shares the use of the house, so it counts as separate only at four cubits. The flag marks a pit or cistern, whose use is apart from the house, so its size does not matter. -/
namespace Talmud.GalleryOfFourCubitsAndThePit
open Catalog

def paragraph4 : List String := ["אמר", "מר", "זוטרא", "והוא", "דהוי", "ארבע", "אמות"]
def paragraph5 : List String := ["אמר", "ליה", "רבינא", "למר", "זוטרא", "לדידך", "דאמרת", "עד", "דהוי", "ארבע", "אמות", "אלא", "מעתה", "גבי", "בור", "דתנן", "לא", "את", "הבור", "ולא", "את", "הדות", "אף", "על", "פי", "שכתב", "לו", "עומקא", "ורומא", "ה\"נ", "אי", "הוו", "ארבע", "אמות", "אין", "אי", "לא", "לא"]
def paragraph6 : List String := ["הכי", "השתא", "התם", "הא", "תשמישתא", "לחוד", "והא", "תשמישתא", "לחוד", "הכא", "אידי", "ואידי", "חדא", "תשמישתא", "היא", "אי", "הוי", "ד'", "אמות", "חשיב", "ואי", "לא", "לא", "חשיב:"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev gallerySoldApart (cubits : Nat) (separateUse : Bool) : Bool := separateUse || 4 ≤ cubits

def inPassage (p : Person) : Bool :=
  if p = «mar-zutra» then decide ((words.drop 0).take 3 = ["אמר", "מר", "זוטרא"]) else
  if p = «ravina-(i)» then decide ((words.drop 7).take 3 = ["אמר", "ליה", "רבינא"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «mar-zutra» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 3).take 4 = ["והוא", "דהוי", "ארבע", "אמות"]) ∧
    (gallerySoldApart 4 u = true ∧ gallerySoldApart 3 false = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (p : Bool) :
    (inPassage «mar-zutra» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 48).take 6 = ["הא", "תשמישתא", "לחוד", "והא", "תשמישתא", "לחוד"]) ∧
    (gallerySoldApart 1 p = p ∧ gallerySoldApart 0 true = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.GalleryOfFourCubitsAndThePit
