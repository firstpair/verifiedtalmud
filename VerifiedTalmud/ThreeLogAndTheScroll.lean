import VerifiedTalmud.Catalog
/-! 14a:6–7. The measure is three log on his head and most of his body. Rav Mesharshiya explains that people reasoned that both are holy; the loss this caused led to the decree. -/
namespace Talmud.ThreeLogAndTheScroll
open Catalog

def paragraph6 : List String := ["וטהור", "שנפלו", "על", "ראשו", "ורובו", "שלשה", "לוגין", "מים", "שאובין", "מ\"ט", "גזרו", "ביה", "רבנן", "טומאה", "דאי", "לא", "הא", "לא", "קיימא", "הא"]
def paragraph7 : List String := ["וספר", "מ\"ט", "גזרו", "ביה", "רבנן", "טומאה", "אמר", "רב", "משרשיא", "שבתחלה", "היו", "מצניעין", "את", "אוכלין", "דתרומה", "אצל", "ס\"ת", "ואמרו", "האי", "קדש", "והאי", "קדש", "כיון", "דקחזו", "דקאתו", "לידי", "פסידא", "גזרו", "ביה", "רבנן", "טומאה"]

def words : List String := paragraph6 ++ paragraph7
abbrev decreedImpure (logs : Nat) (onHeadAndMostOfBody : Bool) : Bool := decide (3 ≤ logs) && onHeadAndMostOfBody
abbrev storedTogether (terumaHoly scrollHoly : Bool) := terumaHoly && scrollHoly

def inPassage (p : Person) : Bool :=
  if p = «rav-mesharshiya» then decide ((words.drop 27).take 2 = ["רב", "משרשיא"]) else
  false

theorem textualCase  :
    (inPassage «rav-mesharshiya» = true ∧
     (words.drop 5).take 4 = ["שלשה", "לוגין", "מים", "שאובין"]) ∧
    (decreedImpure 3 true = true ∧ decreedImpure 2 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rav-mesharshiya» = true ∧
     (words.drop 38).take 4 = ["האי", "קדש", "והאי", "קדש"]) ∧
    (storedTogether a b = true ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.ThreeLogAndTheScroll
