import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 108b:15. The account names a combined four hundred zuz for two messengers. An equal split would require two hundred each. The narrative gives no allocation. Both consultations resulted in prohibition. If each of the two responses is counted once, unanimity leaves no permissive response regardless of how the fee was divided. -/
namespace Talmud.AkivaAndTwoMessengersForFourHundred
open Catalog

def words : List String := ["שכרו", "שני", "בני", "אדם", "בארבע", "מאות", "זוז", "ובאו", "ושאלו", "את", "רבי", "עקיבא", "בבית", "האסורין", "ואסר", "את", "רבי", "יהודה", "בן", "בתירה", "בנציבין", "ואסר"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 10).take 2 = ["רבי", "עקיבא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-betera-(i)» then decide ((words.drop 15).take 5 = ["את", "רבי", "יהודה", "בן", "בתירה"]) else
  false

theorem textualCase (x y : Nat) :
    (participant «rabbi-yehudah-b-betera-(i)» = true) ∧
    ((inPassage «rabbi-akiva» = true ∧
     (words.drop 0).take 7 = ["שכרו", "שני", "בני", "אדם", "בארבע", "מאות", "זוז"]) ∧
    (x+y = 400 → x = y → x = 200 ∧ y = 200)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (prohibited permitted : Nat) :
    (participant «rabbi-yehudah-b-betera-(i)» = true) ∧
    ((inPassage «rabbi-akiva» = true ∧
     (words.drop 8).take 7 = ["ושאלו", "את", "רבי", "עקיבא", "בבית", "האסורין", "ואסר"] ∧
     (words.drop 15).take 7 = ["את", "רבי", "יהודה", "בן", "בתירה", "בנציבין", "ואסר"]) ∧
    (prohibited + permitted = 2 → prohibited = 1+1 → permitted = 0)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

end Talmud.AkivaAndTwoMessengersForFourHundred
