import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 64b:10–12. Rav Zutra bar Toviyya says in the name of Rav: two fingers hold the wings and two the legs, leaving the thumb to stretch the neck. The numbers are the fingers on the wings and on the legs. The baraita calls pinching the difficult rite, and the Gemara objects that the handful of the meal offering and the handful of incense are difficult too, so pinching is one of the difficult rites. -/
namespace Talmud.HowToHoldTheBirdForPinching
open Catalog

def paragraph10 : List String := ["אמר", "רב", "זוטרא", "בר", "טוביה", "אמר", "רב", "כיצד", "מולקין", "חטאת", "העוף", "אוחז", "גפיו", "בשתי", "אצבעות", "ושתי", "רגלים", "בשתי", "אצבעות", "ומותח", "צוארה", "על", "רוחב", "גודלו", "ומולקה"]
def paragraph11 : List String := ["במתניתא", "תנא", "ציפרא", "מלבר", "אוחז", "גפיו", "בשתי", "אצבעות", "ושני", "רגלים", "בשתי", "אצבעות", "ומותח", "צוארו", "על", "רוחב", "שתי", "אצבעותיו", "ומולק", "וזו", "עבודה", "קשה", "שבמקדש"]
def paragraph12 : List String := ["זו", "היא", "ותו", "לא", "והאיכא", "קמיצה", "וחפינה", "אלא", "אימא", "זו", "עבודה", "קשה", "מעבודות", "קשות", "שבמקדש:"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev fingersUsed (forWings forLegs : Nat) : Nat := forWings + forLegs
abbrev hardRites : List String := ["pinching", "handful of the meal offering", "handful of incense"]

def inPassage (p : Person) : Bool :=
  if p = «rav-zutra-b-tuviah» then decide ((words.drop 0).take 5 = ["אמר", "רב", "זוטרא", "בר", "טוביה"]) else
  if p = «rav» then decide ((words.drop 5).take 4 = ["אמר", "רב", "כיצד", "מולקין"]) else
  false

theorem textualCase  :
    (inPassage «rav-zutra-b-tuviah» = true ∧
     inPassage «rav» = true ∧
     (words.drop 11).take 8 = ["אוחז", "גפיו", "בשתי", "אצבעות", "ושתי", "רגלים", "בשתי", "אצבעות"]) ∧
    (fingersUsed 2 2 = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-zutra-b-tuviah» = true ∧
     inPassage «rav» = true ∧
     (words.drop 52).take 3 = ["והאיכא", "קמיצה", "וחפינה"]) ∧
    (hardRites.length = 3 ∧ "pinching" ∈ hardRites) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HowToHoldTheBirdForPinching
