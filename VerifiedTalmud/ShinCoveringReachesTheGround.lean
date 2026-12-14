import VerifiedTalmud.Catalog
/-! 19b:10–12. Layers above the foot: one is “from upon his foot”; two would be “upon what is upon”. Below the knee is valid. It reaches the ground; otherwise, with the covering and the shoe, the removal would be from upon what is upon, two layers, and invalid. Rav Ashi answers differently. -/
namespace Talmud.ShinCoveringReachesTheGround
open Catalog

def paragraph10 : List String := ["והא", "גבי", "חליצה", "דכתיב", "{דברים", "כה", "}", "רגלו", "ותנא", "חלצה", "מן", "הארכובה", "ולמטה", "חליצתה", "כשרה"]
def paragraph11 : List String := ["שאני", "התם", "דאמר", "קרא", "מעל", "רגלו", "אי", "הכי", "למעלה", "מהארכובה", "נמי", "מעל", "ולא", "מעל", "דמעל"]
def paragraph12 : List String := ["אמר", "רב", "פפא", "ש\"מ", "האי", "איסתוירא", "עד", "ארעא", "נחית", "דאי", "סלקא", "דעתך", "מיפסק", "פסיק", "הוה", "ליה", "איסתוירא", "מעל", "ושקא", "מעל", "דמעל", "רב", "אשי", "אמר", "אפילו", "תימא", "מיפסק", "פסיק", "כל", "דבהדי", "כרעא", "ככרעא", "דמי:"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev validRemoval (belowKnee : Bool) (layersAbove : Nat) : Bool := belowKnee && layersAbove ≤ 1

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 30).take 3 = ["אמר", "רב", "פפא"]) else
  if p = «rav-ashi» then decide ((words.drop 51).take 3 = ["רב", "אשי", "אמר"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 9).take 6 = ["חלצה", "מן", "הארכובה", "ולמטה", "חליצתה", "כשרה"]) ∧
    (validRemoval true 1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 30).take 9 = ["אמר", "רב", "פפא", "ש\"מ", "האי", "איסתוירא", "עד", "ארעא", "נחית"]) ∧
    (validRemoval true 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShinCoveringReachesTheGround
