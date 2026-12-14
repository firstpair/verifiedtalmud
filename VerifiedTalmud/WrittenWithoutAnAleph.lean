import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 90b:6–7. The full spelling has five letters; Rava bar Mari notes it lacks an aleph. The first flag marks a fully spelled sin offering, the second the absence of “according to the ordinance”, which Ravina reads as fixing another order; the festival bulls also have it. -/
namespace Talmud.WrittenWithoutAnAleph
open Catalog

def paragraph6 : List String := ["אמרי", "במערבא", "משמיה", "דרבא", "בר", "מרי", "חטאת", "עבודת", "כוכבים", "חסר", "א'", "(במדבר", "טו,", "כד)", "לחטת", "כתיב", "רבינא", "אמר", "כמשפט", "כתיב", "בהו"]
def paragraph7 : List String := ["השתא", "דאתית", "להכי", "אפילו", "תימא", "פרים", "דחג", "נמי", "כמשפטם", "כתיב", "בהו:"]

def words : List String := paragraph6 ++ paragraph7
abbrev sinOfferingFirst (fullSpelling noPrescribedOrder : Bool) := fullSpelling && noPrescribedOrder

def inPassage (p : Person) : Bool :=
  if p = «rava-b-mari» then decide ((words.drop 2).take 4 = ["משמיה", "דרבא", "בר", "מרי"]) else
  if p = «ravina-(i)» then decide ((words.drop 16).take 2 = ["רבינא", "אמר"]) else
  false

theorem textualCase (f d : Nat) :
    (inPassage «rava-b-mari» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 14).take 2 = ["לחטת", "כתיב"]) ∧
    (f = 5 → d = f - 1 → d = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (f o : Bool) :
    (inPassage «rava-b-mari» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 24).take 8 = ["אפילו", "תימא", "פרים", "דחג", "נמי", "כמשפטם", "כתיב", "בהו:"]) ∧
    (sinOfferingFirst f o = true ↔ (f = true ∧ o = true)) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases o <;> decide

end Talmud.WrittenWithoutAnAleph
