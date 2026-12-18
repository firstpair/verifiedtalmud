import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 55a:6–8. Each mnemonic orders the six psalms of the intermediate days by their initials; numbering the psalms by the baraita’s days, Rav Pappa’s order swaps the fourth and fifth. The verse teaches that the blasts are lengthened, not that each additional offering gets its own blasts. With two additional offerings the model gives one set of blasts when they are only lengthened and two when multiplied.  -/
namespace Talmud.MnemonicsForTheIntermediateDays
open Catalog

def paragraph6 : List String := ["רב", "ספרא", "מנח", "בהו", "סימנא", "הומבה\"י", "רב", "פפא", "מנח", "בהו", "סמנא", "הומהב\"י", "וסימנך", "אמבוהא", "דספרי"]
def paragraph7 : List String := ["תיובתא", "דר'", "אחא", "בר", "חנינא", "תיובתא", "והא", "ר'", "אחא", "בר", "חנינא", "קרא", "ומתניתא", "קאמר"]
def paragraph8 : List String := ["אמר", "רבינא", "לומר", "שמאריכין", "בתקיעות", "רבנן", "דקיסרי", "משמיה", "דר'", "אחא", "אמרי", "לומר", "שמרבה", "בתוקעין"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev safraOrder : List Nat := [1, 2, 3, 4, 5, 6]
abbrev pappaOrder : List Nat := [1, 2, 3, 5, 4, 6]
abbrev blasts (additionalOfferings : Nat) (extendOnly : Bool) : Nat := if extendOnly then 1 else additionalOfferings

def inPassage (p : Person) : Bool :=
  if p = «rav-safra» then decide ((words.drop 0).take 2 = ["רב", "ספרא"]) else
  if p = «rav-pappa» then decide ((words.drop 6).take 2 = ["רב", "פפא"]) else
  if p = «rabbi-aha-b-rabbi-hanina» then decide ((words.drop 17).take 3 = ["אחא", "בר", "חנינא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «ravina-unspecified» then decide ((paragraph8.drop 1).take 1 = ["רבינא"]) else
  false

theorem textualCase  :
    (participant «ravina-unspecified» = true) ∧
    ((inPassage «rav-safra» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rabbi-aha-b-rabbi-hanina» = true ∧
     (words.drop 0).take 5 = ["רב", "ספרא", "מנח", "בהו", "סימנא"]) ∧
    (pappaOrder ≠ safraOrder ∧ pappaOrder.length = safraOrder.length ∧ ((safraOrder.zip pappaOrder).filter (fun x => x.1 != x.2)).length = 2)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (participant «ravina-unspecified» = true) ∧
    ((inPassage «rav-safra» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rabbi-aha-b-rabbi-hanina» = true ∧
     (words.drop 31).take 3 = ["לומר", "שמאריכין", "בתקיעות"]) ∧
    (blasts 2 true = 1 ∧ blasts 2 false = 2)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MnemonicsForTheIntermediateDays
