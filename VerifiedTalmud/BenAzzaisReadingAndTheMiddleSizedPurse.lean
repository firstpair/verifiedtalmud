import VerifiedTalmud.Catalog
/-! 31b:2–4. The question and suggested formulation both contrast throwing with walking. The first version inserts the question word before the exemption. The large and small cases have opposite but already clear customary practices. The remaining case is neither extreme. -/
namespace Talmud.BenAzzaisReadingAndTheMiddleSizedPurse
open Catalog

def paragraph2 : List String := ["אלא", "הא", "מני", "בן", "עזאי", "היא", "דאמר", "מהלך", "כעומד", "דמי", "אבל", "זורק", "מאי", "פטור", "ניפלוג", "[וניתני]", "בדידה", "במה", "דברים", "אמורים", "במהלך", "אבל", "זורק", "פטור"]
def paragraph3 : List String := ["מגרר", "ויוצא", "איצטריכא", "ליה", "ס\"ד", "אמינא", "אין", "דרך", "הוצאה", "בכך", "קמ\"ל"]
def paragraph4 : List String := ["ובמאי", "אי", "ברברבי", "אורחיה", "הוא", "אי", "בזוטרי", "לאו", "אורחיה", "הוא", "אלא", "במיצעי"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev unresolved112 (large small : Bool) := !large && !small

def inPassage (p : Person) : Bool :=
  if p = «shimon-b-azzai» then decide ((words.drop 3).take 2 = ["בן", "עזאי"]) else
  false

theorem textualCase  :
    (inPassage «shimon-b-azzai» = true ∧
     (words.drop 3).take 7 = ["בן", "עזאי", "היא", "דאמר", "מהלך", "כעומד", "דמי"] ∧
     (words.drop 10).take 4 = ["אבל", "זורק", "מאי", "פטור"] ∧
     (words.drop 21).take 3 = ["אבל", "זורק", "פטור"]) ∧
    ((paragraph2.drop 10).take 2 = (paragraph2.reverse.take 3).reverse.take 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (l s : Bool) :
    (inPassage «shimon-b-azzai» = true ∧
     (words.drop 24).take 4 = ["מגרר", "ויוצא", "איצטריכא", "ליה"] ∧
     (words.drop 36).take 11 = ["אי", "ברברבי", "אורחיה", "הוא", "אי", "בזוטרי", "לאו", "אורחיה", "הוא", "אלא", "במיצעי"]) ∧
    (unresolved112 l s = true ↔ (l || s) = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases s <;> decide

end Talmud.BenAzzaisReadingAndTheMiddleSizedPurse
