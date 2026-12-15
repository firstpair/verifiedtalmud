import VerifiedTalmud.Catalog
/-! 49b:4–5. The first flag says the buyer bought from the husband first, the second that the wife can say she only did it to please her husband. When both hold, her sale does not bind her and the purchase is void. The first flag says the field is one of the three special fields (such as one written into her marriage contract), the second that it is other property. Rabbah bar Rav Huna limits the claim to the three fields. -/
namespace Talmud.PleasingHerHusbandInThreeFields
open Catalog

def paragraph4 : List String := ["מי", "לא", "תנן", "לקח", "מן", "האיש", "וחזר", "ולקח", "מן", "האשה", "מקחו", "בטל", "אלמא", "אמרה", "נחת", "רוח", "עשיתי", "לבעלי", "הכא", "נמי", "תימא", "נחת", "רוח", "עשיתי", "לבעלי"]
def paragraph5 : List String := ["הא", "איתמר", "עלה", "אמר", "רבה", "בר", "רב", "הונא", "לא", "נצרכה", "אלא", "באותן", "שלש", "שדות", "אחת", "שכתב", "לה", "בכתובתה"]

def words : List String := paragraph4 ++ paragraph5
abbrev buyerKeeps (boughtFromHusbandFirst canClaimPleasing : Bool) : Bool := !(boughtFromHusbandFirst && canClaimPleasing)
abbrev canClaimPleasing (specialField otherProperty : Bool) : Bool := specialField

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-rav-huna» then decide ((words.drop 28).take 5 = ["אמר", "רבה", "בר", "רב", "הונא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 3).take 9 = ["לקח", "מן", "האיש", "וחזר", "ולקח", "מן", "האשה", "מקחו", "בטל"]) ∧
    (buyerKeeps true true = false ∧ buyerKeeps false c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (o : Bool) :
    (inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 33).take 6 = ["לא", "נצרכה", "אלא", "באותן", "שלש", "שדות"]) ∧
    (buyerKeeps true (canClaimPleasing true o) = false ∧ buyerKeeps true (canClaimPleasing false o) = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.PleasingHerHusbandInThreeFields
