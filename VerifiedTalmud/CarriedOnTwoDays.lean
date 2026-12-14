import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 33b:9. Rav Pappa was sitting and stating the teaching. One on the first day and one on the second. -/
namespace Talmud.CarriedOnTwoDays
open Catalog

def words : List String := ["יתיב", "רב", "פפא", "וקא", "אמר", "להא", "שמעתא", "איתיביה", "רב", "בר", "שבא", "לרב", "פפא", "כיצד", "הוא", "עושה", "מוליכו", "בראשון", "ומחשיך", "עליו", "ונוטלו", "ובא", "לו", "בשני", "מחשיך", "עליו", "ואוכלו", "ובא", "לו"]

abbrev objectsTo (p : Person) : Option Person := if p = «rav-bar-sheva» then some «rav-pappa» else none

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 1).take 2 = ["רב", "פפא"]) else
  if p = «rav-bar-sheva» then decide ((words.drop 8).take 3 = ["רב", "בר", "שבא"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-bar-sheva» = true ∧
     (words.drop 7).take 6 = ["איתיביה", "רב", "בר", "שבא", "לרב", "פפא"]) ∧
    (objectsTo «rav-bar-sheva» = some «rav-pappa») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (first second : Nat) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-bar-sheva» = true ∧
     (words.drop 16).take 8 = ["מוליכו", "בראשון", "ומחשיך", "עליו", "ונוטלו", "ובא", "לו", "בשני"]) ∧
    (first = 1 → second = 1 → first + second = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.CarriedOnTwoDays
