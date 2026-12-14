import VerifiedTalmud.Catalog
/-! 46a:17–18. Rav Pappi is concerned; Rav Pappa is not. The objection notes that the view speaks of a mere concern, which does not establish adulthood for ḥalitza. -/
namespace Talmud.FallenHairsConcern
open Catalog

def paragraph17 : List String := ["הניחא", "למ\"ד", "חוששין", "אלא", "למ\"ד", "אין", "חוששין", "מאי", "איכא", "למימר", "דאיתמר", "רב", "פפא", "אמר", "אין", "חוששין", "שמא", "נשרו", "רב", "פפי", "אמר", "חוששין", "הני", "מילי", "לענין", "חליצה", "אבל", "לענין", "מיאון", "חוששין"]
def paragraph18 : List String := ["מכלל", "דמ\"ד", "חוששין", "חולצת", "והא", "חוששין", "בעלמא", "קאמר"]

def words : List String := paragraph17 ++ paragraph18
abbrev concerned (p : Person) : Bool := if p = «rav-pappi» then true else false
abbrev halitzaAllowed (concern : Bool) := !concern

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 11).take 3 = ["רב", "פפא", "אמר"]) else
  if p = «rav-pappi» then decide ((words.drop 18).take 3 = ["רב", "פפי", "אמר"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-pappi» = true ∧
     (words.drop 11).take 11 = ["רב", "פפא", "אמר", "אין", "חוששין", "שמא", "נשרו", "רב", "פפי", "אמר", "חוששין"]) ∧
    (concerned «rav-pappi» = true ∧ concerned «rav-pappa» = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-pappi» = true ∧
     (words.drop 34).take 4 = ["והא", "חוששין", "בעלמא", "קאמר"]) ∧
    (halitzaAllowed c = false ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.FallenHairsConcern
