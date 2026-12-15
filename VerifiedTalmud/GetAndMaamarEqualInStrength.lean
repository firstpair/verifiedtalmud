import VerifiedTalmud.Catalog
/-! 27b:1–3. The first flag says the earlier act is stronger, the second that the later act is of the same kind. The mishna says a get works after a ma’amar and a ma’amar after a get, so neither is stronger. If either were stronger, the other would not take effect after it; since both do, they are equal and neither woman has priority. -/
namespace Talmud.GetAndMaamarEqualInStrength
open Catalog

def paragraph1 : List String := ["בעלת", "הגט", "ובעלת", "מאמר", "איזו", "מהן", "קודמת", "בעלת", "הגט", "עדיפא", "משום", "דאתחיל", "בה", "בחליצה", "או", "דלמא", "בעלת", "מאמר", "עדיפא", "משום", "דקרובה", "לביאה"]
def paragraph2 : List String := ["אמר", "רב", "אשי", "ת\"ש", "ומודה", "ר\"ג", "שיש", "גט", "אחר", "מאמר", "ומאמר", "אחר", "גט"]
def paragraph3 : List String := ["אי", "גט", "עדיף", "לא", "ליהני", "מאמר", "אבתריה", "ואי", "מאמר", "עדיף", "לא", "ליהני", "גט", "אבתריה", "אלא", "לאו", "ש\"מ", "כי", "הדדי", "נינהו", "ש\"מ"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev laterActTakes (earlierStronger : Bool) (sameKind : Bool) : Bool := !earlierStronger && !sameKind

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 22).take 3 = ["אמר", "רב", "אשי"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 28).take 7 = ["שיש", "גט", "אחר", "מאמר", "ומאמר", "אחר", "גט"]) ∧
    (laterActTakes false false = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 35).take 7 = ["אי", "גט", "עדיף", "לא", "ליהני", "מאמר", "אבתריה"]) ∧
    (laterActTakes true s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.GetAndMaamarEqualInStrength
