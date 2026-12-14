import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 52b:4. Rav Pappa sat and stated the teaching, and Rav Yosef bar Shemaya objected. The proposal was that a case depending on “if it happened” is not listed. This case is of that kind and is listed. -/
namespace Talmud.HandfulOfferedOutside
open Catalog

def words : List String := ["דאי", "לא", "קתני", "יתיב", "רב", "פפא", "וקאמר", "לה", "להא", "שמעתא", "אמר", "ליה", "רב", "יוסף", "בר", "שמעיה", "לרב", "פפא", "והא", "מעלה", "קומץ", "בחוץ", "דאי", "הוה", "וקתני"]

abbrev proposedRule (hypothetical : Bool) := !hypothetical
abbrev taught (_hypothetical : Bool) := true
abbrev challenges (p : Person) : Option Person := if p = «rav-yosef-b-shemaya» then some «rav-pappa» else none

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-shemaya» then decide ((words.drop 12).take 4 = ["רב", "יוסף", "בר", "שמעיה"]) else
  if p = «rav-pappa» then decide ((words.drop 16).take 2 = ["לרב", "פפא"]) else
  false

theorem textualCase  :
    (inPassage «rav-yosef-b-shemaya» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 10).take 8 = ["אמר", "ליה", "רב", "יוסף", "בר", "שמעיה", "לרב", "פפא"]) ∧
    (challenges «rav-yosef-b-shemaya» = some «rav-pappa») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yosef-b-shemaya» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 18).take 7 = ["והא", "מעלה", "קומץ", "בחוץ", "דאי", "הוה", "וקתני"]) ∧
    (taught true ≠ proposedRule true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HandfulOfferedOutside
