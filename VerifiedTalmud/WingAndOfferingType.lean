import VerifiedTalmud.Catalog
/-! 66a:4–5, 66a:7–8, 66a:9–10. Use a numerical majority as the rationale for preferring the body. The body alone exceeds half, while the head alone does not. For a sin offering require the lower location, sin-offering procedure and correct designation. Validity and fulfillment coincide. Only at the upper location with burnt-offering procedure can an incorrect designation preserve validity while denying fulfillment. -/
namespace Talmud.WingAndOfferingType
open Catalog

def paragraph4 : List String := ["מיצה", "דם", "הגוף:", "ת\"ר", "עולה", "אע\"פ", "שמיצה", "דם", "הגוף", "ולא", "מיצה", "דם", "הראש", "יכול", "מיצה", "דם", "הראש", "ולא", "מיצה", "דם", "הגוף", "ת\"ל", "הוא"]
def paragraph5 : List String := ["מאי", "תלמודא", "אמר", "רבינא", "מסתברא", "דרוב", "דמים", "בגוף", "שכיחי:"]
def paragraph7 : List String := ["מתני'", "חטאת", "העוף", "שעשאה", "למטה", "כמעשה", "חטאת", "לשם", "חטאת", "כשירה"]
def paragraph8 : List String := ["כמעשה", "חטאת", "לשם", "עולה", "כמעשה", "עולה", "לשם", "חטאת", "כמעשה", "עולה", "לשם", "עולה", "פסולה", "עשאה", "למעלה", "כמעשה", "כולן", "פסולה"]
def paragraph9 : List String := ["עולת", "העוף", "שעשאה", "למעלה", "כמעשה", "עולה", "לשם", "עולה", "כשירה", "כמעשה", "עולה", "לשם", "חטאת", "כשירה", "ובלבד", "שלא", "עלתה", "לבעליה"]
def paragraph10 : List String := ["כמעשה", "חטאת", "לשם", "עולה", "כמעשה", "חטאת", "לשם", "חטאת", "פסולה", "עשאה", "למטה", "כמעשה", "כולן", "פסולה:"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10
def sufficient (head body : Nat) (useHead useBody : Bool) :=
  (if useHead then head else 0) + (if useBody then body else 0) > (head + body) / 2
def bird (burnt high burntRite burntName : Bool) :=
  let sound := (burnt == high) && (burnt == burntRite)
  (sound && (burnt || !burntName), sound && (burnt == burntName))

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 25).take 2 = ["אמר", "רבינא"]) else
  false

theorem moreBlood (h b : Nat) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 14).take 7 = ["מיצה", "דם", "הראש", "ולא", "מיצה", "דם", "הגוף"] ∧
     (words.drop 28).take 4 = ["דרוב", "דמים", "בגוף", "שכיחי:"]) ∧
    (h < b → sufficient h b false true ∧ ¬ sufficient h b true false) := by
  refine ⟨by decide, ?_⟩
  unfold sufficient; simp <;> omega

theorem sinOffering (high rite name : Bool) :
    ((words.drop 33).take 4 = ["חטאת", "העוף", "שעשאה", "למטה"] ∧
     (words.drop 55).take 5 = ["עשאה", "למעלה", "כמעשה", "כולן", "פסולה"]) ∧
    (bird false high rite name = (true,true) ↔ high = false ∧ rite = false ∧ name = false) := by
  refine ⟨by decide, ?_⟩
  cases high <;> cases rite <;> cases name <;> decide

theorem burntOffering (high rite name : Bool) :
    ((words.drop 74).take 4 = ["ובלבד", "שלא", "עלתה", "לבעליה"] ∧
     (words.drop 87).take 5 = ["עשאה", "למטה", "כמעשה", "כולן", "פסולה:"]) ∧
    (bird true high rite name = (true,false) ↔ high = true ∧ rite = true ∧ name = false) := by
  refine ⟨by decide, ?_⟩
  cases high <;> cases rite <;> cases name <;> decide

end Talmud.WingAndOfferingType
