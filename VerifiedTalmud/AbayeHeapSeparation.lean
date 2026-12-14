import VerifiedTalmud.Catalog
/-! 128a:2–3. Compare a tithe-only test with Abaye’s answer. Heap means the grain had reached the heap before separation. Tithe records the tithe of the tithe and great the large terumah. Hold both actual separations fixed and compare the heap with the earlier stage. -/
namespace Talmud.AbayeHeapSeparation
open Catalog

def paragraph2 : List String := ["ולא", "מעשר", "ראשון", "וכו':", "פשיטא", "לא", "צריכא", "שהקדימו", "בכרי", "שנטל", "ממנו", "מעשר", "ולא", "נטלה", "ממנו", "תרומה", "גדולה", "מהו", "דתימא", "כדאמר", "ליה", "רב", "פפא", "לאביי", "קמ\"ל", "כדשני", "ליה", "אביי:"]
def paragraph3 : List String := ["ולא", "את", "מעשר", "שני", "וכו':", "פשיטא", "לא", "צריכא", "דנפדו", "ולא", "נפדו", "כהלכתן", "מעשר", "שפדאו", "על", "גבי", "אסימון", "דרחמנא", "אמר", "(דברים", "יד,", "כה)", "וצרת", "הכסף", "בידך", "דבר", "שיש", "בו", "צורה", "הקדש", "שחיללו", "על", "גבי", "קרקע", "דרחמנא", "אמר", "ונתן", "הכסף", "וקם", "לו:"]

def words : List String := paragraph2 ++ paragraph3
abbrev cleared (authority : Person) (heap tithe great : Bool) := decide (authority = «abaye») && tithe && (!heap || great)

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 22).take 1 = ["פפא"]) else
  if p = «abaye» then decide ((words.drop 23).take 1 = ["לאביי"]) else
  false

theorem textualCase (heap tithe great : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 7).take 10 = ["שהקדימו", "בכרי", "שנטל", "ממנו", "מעשר", "ולא", "נטלה", "ממנו", "תרומה", "גדולה"] ∧
     (words.drop 25).take 3 = ["כדשני", "ליה", "אביי:"]) ∧
    (cleared «abaye» heap tithe great ≠ tithe ↔ heap = true ∧ tithe = true ∧ great = false) := by
  refine ⟨by decide, ?_⟩
  cases heap <;> cases tithe <;> cases great <;> decide

theorem consequence (t g : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 19).take 5 = ["כדאמר", "ליה", "רב", "פפא", "לאביי"]) ∧
    (cleared «abaye» true t g ≠ cleared «abaye» false t g ↔ t = true ∧ g = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases g <;> decide

end Talmud.AbayeHeapSeparation
