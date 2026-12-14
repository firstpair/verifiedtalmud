import VerifiedTalmud.Catalog
/-! 69a:1–2. There the creature had disintegrated; the question concerns one that had not. Rav Hillel, who cites the case, has no catalog entry, and Rav Kahana is not linked because of namesakes. One part of teruma in a hundred of ordinary produce. Rav Taḥlifa bar Giza, who objects, has no catalog entry; Ravina is not linked because two sages bear the name. -/
namespace Talmud.OneInAHundredAndOne
open Catalog

def paragraph1 : List String := ["נפל", "לגו", "חלא", "מאי", "א\"ל", "רב", "הילל", "לרב", "אשי", "הוה", "עובדא", "בי", "רב", "כהנא", "ואסר", "רב", "כהנא", "א\"ל", "ההוא", "אימרטוטי", "אימרטט"]
def paragraph2 : List String := ["רבינא", "סבר", "לשעורי", "במאה", "וחד", "אמר", "לא", "גרע", "מתרומה", "דתנן", "תרומה", "עולה", "באחד", "ומאה", "א\"ל", "רב", "תחליפא", "בר", "גיזא", "לרבינא", "דלמא", "כתבלין", "של", "תרומה", "בקדירה", "דמי", "דלא", "בטיל", "טעמייהו"]

def words : List String := paragraph1 ++ paragraph2
abbrev precedent (shreddedThere shreddedHere : Bool) := shreddedThere == shreddedHere

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 7).take 3 = ["לרב", "אשי", "הוה"]) else
  false

theorem textualCase  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 18).take 3 = ["ההוא", "אימרטוטי", "אימרטט"]) ∧
    (precedent true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t h : Nat) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 31).take 4 = ["תרומה", "עולה", "באחד", "ומאה"]) ∧
    (t = 1 → h = 100 → t + h = 101) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.OneInAHundredAndOne
