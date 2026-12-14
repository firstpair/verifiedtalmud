import VerifiedTalmud.Catalog
/-! 8a:6. Count the side ending at the sea and the side ending at the refuse heap. The flags record a ruling to permit and a ruling to forbid. The report says he gave neither. -/
namespace Talmud.AlleyBetweenSeaAndHeap
open Catalog

def words : List String := ["ומנא", "תימרא", "דשני", "לן", "בין", "רחבה", "דרבים", "לרחבה", "דיחיד", "דאמר", "רבין", "בר", "רב", "אדא", "אמר", "רבי", "יצחק", "מעשה", "במבוי", "אחד", "שצידו", "אחד", "כלה", "לים", "וצידו", "אחד", "כלה", "לאשפה", "ובא", "מעשה", "לפני", "רבי", "ולא", "אמר", "בה", "לא", "היתר", "ולא", "איסור"]

abbrev ruled (permit forbid : Bool) := permit || forbid

def inPassage (p : Person) : Bool :=
  if p = «ravin-b-rav-adda» then decide ((words.drop 10).take 4 = ["רבין", "בר", "רב", "אדא"]) else
  if p = «rabi» then decide ((words.drop 30).take 2 = ["לפני", "רבי"]) else
  false

theorem textualCase (s g : Nat) :
    (inPassage «ravin-b-rav-adda» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 20).take 8 = ["שצידו", "אחד", "כלה", "לים", "וצידו", "אחד", "כלה", "לאשפה"]) ∧
    (s = 1 → g = 1 → s + g = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (p f : Bool) :
    (inPassage «ravin-b-rav-adda» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 32).take 7 = ["ולא", "אמר", "בה", "לא", "היתר", "ולא", "איסור"]) ∧
    (ruled false false = false ∧ (ruled p f = false ↔ p = false ∧ f = false)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases f <;> decide

end Talmud.AlleyBetweenSeaAndHeap
