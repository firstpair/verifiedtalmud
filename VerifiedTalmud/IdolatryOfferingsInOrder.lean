import VerifiedTalmud.Catalog
/-! 13a:4–5. The full spelling has five letters with the prefix; the verse writes it without the alef. Rava bar Mari, in whose name this is said, has no catalog entry; Rava gives a different reason. Number them 2, 3 and 4 after the bull for idolatry. The reasons given are public before individual and king before commoner. -/
namespace Talmud.IdolatryOfferingsInOrder
open Catalog

def paragraph4 : List String := ["פר", "עבודת", "כוכבים", "קודם", "לשעיר", "עבודת", "כוכבים", "אמאי", "האי", "חטאת", "והאי", "עולה", "אמרי", "במערבא", "משמיה", "דרבא", "בר", "מרי", "חטאת", "עבודת", "כוכבים", "חסירא", "אל\"ף", "(במדבר", "טו,", "כד)", "לחטת", "כתיב", "רבא", "אמר", "כמשפט", "כתיב", "ביה"]
def paragraph5 : List String := ["שעיר", "עבודת", "כוכבים", "קודם", "לשעיר", "נשיא", "מ\"ט", "האי", "צבור", "והאי", "יחיד", "שעיר", "נשיא", "קודם", "לשעירת", "יחיד", "מ\"ט", "האי", "מלך", "והאי", "הדיוט"]

def words : List String := paragraph4 ++ paragraph5
abbrev precedes (a b : Nat) := decide (a < b)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 28).take 2 = ["רבא", "אמר"]) else
  false

theorem textualCase (full written : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 12).take 10 = ["אמרי", "במערבא", "משמיה", "דרבא", "בר", "מרי", "חטאת", "עבודת", "כוכבים", "חסירא"]) ∧
    (full = 5 → written + 1 = full → written = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 33).take 6 = ["שעיר", "עבודת", "כוכבים", "קודם", "לשעיר", "נשיא"] ∧
     (words.drop 44).take 5 = ["שעיר", "נשיא", "קודם", "לשעירת", "יחיד"]) ∧
    (precedes 2 3 = true ∧ precedes 3 4 = true ∧ precedes 2 4 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IdolatryOfferingsInOrder
