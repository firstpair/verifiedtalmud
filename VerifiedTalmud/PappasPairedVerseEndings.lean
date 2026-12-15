import VerifiedTalmud.Catalog
/-! 111a:8–10. Compare the marked opening and closing tokens of the instruction. This records a recitation tradition without asserting its efficacy. Both instructions pair equal boundaries, and the second substitutes a different term at both positions. -/
namespace Talmud.PappasPairedVerseEndings
open Catalog

def paragraph8 : List String := ["ת\"ר", "שלשה", "אין", "ממצעין", "ולא", "מתמצעין", "ואלו", "הן", "הכלב", "והדקל", "והאשה", "וי\"א", "אף", "החזיר", "וי\"א", "אף", "הנחש"]
def paragraph9 : List String := ["ואי", "ממצעין", "מאי", "תקנתיה", "אמר", "רב", "פפא", "נפתח", "באל", "ונפסיק", "באל"]
def paragraph10 : List String := ["א\"נ", "נפתח", "בלא", "ונפסיק", "בלא"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev firstPair := (paragraph9[8]?, paragraph9[10]?)
abbrev secondPair := (paragraph10[2]?, paragraph10[4]?)

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 22).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 21).take 7 = ["אמר", "רב", "פפא", "נפתח", "באל", "ונפסיק", "באל"]) ∧
    (firstPair = (some "באל",some "באל")) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 28).take 5 = ["א\"נ", "נפתח", "בלא", "ונפסיק", "בלא"]) ∧
    (secondPair = (some "בלא",some "בלא") ∧ firstPair.1 ≠ secondPair.1 ∧ firstPair.2 ≠ secondPair.2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PappasPairedVerseEndings
