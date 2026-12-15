import VerifiedTalmud.Catalog
/-! 65b:1–3. Assume a ferryman was arranged. Either shifting the risk by agreement or providing substitute containers answers the separate concern about the jugs. Fix the agreement about risk. A prior arrangement or the stated signal explains how the crossing occurred without the seller performing the work. -/
namespace Talmud.PaymentInJugsAndTheCrossing
open Catalog

def paragraph1 : List String := ["הוה", "שפיך", "להו", "חמרא", "לעובדי", "כוכבים", "ואזיל", "מעבר", "להו", "מעברא", "ויהבו", "ליה", "גולפי", "באגרא", "אתו", "אמרו", "ליה", "לאביי", "א\"ל", "כי", "קא", "טרח", "בהתירא", "קא", "טרח"]
def paragraph2 : List String := ["והא", "רוצה", "בקיומו", "דלא", "נצטרו", "זיקי", "דמתני", "בהדייהו", "א\"נ", "דמייתו", "פריסדקי", "בהדייהו"]
def paragraph3 : List String := ["והא", "קא", "מעבר", "להו", "מעברא", "דקא", "טרח", "באיסורא", "דא\"ל", "למברויא", "מעיקרא", "א\"נ", "דנקיטי", "ביה", "קיטרי:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev answers (stipulation spare arranged signal : Bool) := (stipulation || spare) && (arranged || signal)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 17).take 1 = ["לאביי"]) else
  false

theorem textualCase (s b : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 25).take 3 = ["והא", "רוצה", "בקיומו"] ∧
     (words.drop 31).take 6 = ["דמתני", "בהדייהו", "א\"נ", "דמייתו", "פריסדקי", "בהדייהו"]) ∧
    (answers s b true false = true ↔ s = true ∨ b = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases b <;> decide

theorem consequence (a k : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 37).take 5 = ["והא", "קא", "מעבר", "להו", "מעברא"] ∧
     (words.drop 45).take 7 = ["דא\"ל", "למברויא", "מעיקרא", "א\"נ", "דנקיטי", "ביה", "קיטרי:"]) ∧
    (answers true false a k = true ↔ a = true ∨ k = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases k <;> decide

end Talmud.PaymentInJugsAndTheCrossing
