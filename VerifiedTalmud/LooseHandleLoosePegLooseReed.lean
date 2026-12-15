import VerifiedTalmud.Catalog
/-! 32a:1. Even a peg in a wall is loose; each Sage gives a firmer example than the one before. Even a reed in a woven mat is loose; his example is the last of the three. -/
namespace Talmud.LooseHandleLoosePegLooseReed
open Catalog

def words : List String := ["שופתא", "בקופינא", "דמרא", "רפיא", "רב", "יוסף", "אמר", "אפילו", "סיכתא", "בדפנא", "רפיא", "רב", "אחא", "בר", "יעקב", "אמר", "אפילו", "קניא", "בכופתא", "רפיא:"]

abbrev exampleOf (p : Person) : String := if p = «rav-yosef-b-chiyya» then "peg in a wall" else if p = «rav-aha-b-yaakov» then "reed in a mat" else "handle in a hoe"
abbrev examples : List String := ["handle in a hoe", "peg in a wall", "reed in a mat"]

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 4).take 2 = ["רב", "יוסף"]) else
  if p = «rav-aha-b-yaakov» then decide ((words.drop 11).take 4 = ["רב", "אחא", "בר", "יעקב"]) else
  false

theorem textualCase  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 4).take 7 = ["רב", "יוסף", "אמר", "אפילו", "סיכתא", "בדפנא", "רפיא"]) ∧
    (exampleOf «rav-yosef-b-chiyya» = "peg in a wall" ∧ examples.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 11).take 8 = ["רב", "אחא", "בר", "יעקב", "אמר", "אפילו", "קניא", "בכופתא"]) ∧
    (exampleOf «rav-aha-b-yaakov» = "reed in a mat" ∧ examples.getLast? = some (exampleOf «rav-aha-b-yaakov»)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LooseHandleLoosePegLooseReed
