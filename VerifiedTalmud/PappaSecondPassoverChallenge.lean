import VerifiedTalmud.Catalog
/-! 9a:18. On 9b:1 the second Passover supplies redress for the first under one view. That connection supports the comparison. Treating the second Passover as an independent festival removes the premise used in this answer. -/
namespace Talmud.PappaSecondPassoverChallenge
open Catalog

def words : List String := ["מתקיף", "לה", "רב", "פפא", "הניחא", "למאן", "דאמר", "פסח"]

def context9bp1 : List String := ["שני", "תשלומין", "דראשון", "הוא", "אלא", "למ\"ד", "שני", "רגל", "בפני", "עצמו", "הוא", "מאי", "איכא", "למימר"]
def analogyWorks (independent : Bool) : Bool := !independent

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 2).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 0).take 8 = ["מתקיף", "לה", "רב", "פפא", "הניחא", "למאן", "דאמר", "פסח"]) ∧
    ((context9bp1.drop 0).take 14 = ["שני", "תשלומין", "דראשון", "הוא", "אלא", "למ\"ד", "שני", "רגל", "בפני", "עצמו", "הוא", "מאי", "איכא", "למימר"] ∧ (analogyWorks false = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (independent : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 0).take 8 = ["מתקיף", "לה", "רב", "פפא", "הניחא", "למאן", "דאמר", "פסח"]) ∧
    ((context9bp1.drop 0).take 14 = ["שני", "תשלומין", "דראשון", "הוא", "אלא", "למ\"ד", "שני", "רגל", "בפני", "עצמו", "הוא", "מאי", "איכא", "למימר"] ∧ (analogyWorks independent = false ↔ independent = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases independent <;> decide

end Talmud.PappaSecondPassoverChallenge
