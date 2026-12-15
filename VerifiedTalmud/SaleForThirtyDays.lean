import VerifiedTalmud.Catalog
/-! 68a:25–26. Rav Naḥman explains it as excluding a sale for thirty days. The first flag marks a sale after the owner’s despair, the second a transfer for thirty days only. Rabbi Elazar (ben Pedat, assumed) also holds that the liability arises after despair: before despair there is none, whatever the length of the sale. -/
namespace Talmud.SaleForThirtyDays
open Catalog

def paragraph25 : List String := ["ת\"ש", "וטבחו", "ומכרו", "מה", "טביחה", "שאינה", "חוזרת", "אף", "מכירה", "שאינה", "חוזרת", "אימת", "אילימא", "לפני", "יאוש", "אמאי", "אינה", "חוזרת", "אלא", "לאחר", "יאוש", "וש\"מ", "חיובא", "לאחר", "יאוש", "הוא", "תרגמה", "רב", "נחמן", "פרט", "לשהקנה", "לו", "לשלשים", "יום"]
def paragraph26 : List String := ["ואף", "ר'", "אלעזר", "סבר", "חיוביה", "לאחר", "יאוש", "הוא", "דאמר", "ר'", "אלעזר"]

def words : List String := paragraph25 ++ paragraph26
abbrev liable (afterDespair forThirtyDays : Bool) : Bool := afterDespair && !forThirtyDays

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 26).take 3 = ["תרגמה", "רב", "נחמן"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 42).take 3 = ["דאמר", "ר'", "אלעזר"]) else
  false

theorem textualCase  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 29).take 5 = ["פרט", "לשהקנה", "לו", "לשלשים", "יום"]) ∧
    (liable true true = false ∧ liable true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 38).take 4 = ["חיוביה", "לאחר", "יאוש", "הוא"]) ∧
    (liable false t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.SaleForThirtyDays
