import VerifiedTalmud.Catalog
/-! 104b:11–12. The reply supplies a counterreading. The last clause concerns flesh and the earlier one sacrificial portions. Model the proposed cause and the two alternatives in this reply. Either alternative suffices to block the inference of delay. -/
namespace Talmud.TwoReadingsOfDisqualificationOnDeparture
open Catalog

def paragraph11 : List String := ["והא", "מדקתני", "סיפא", "כולן", "מועלין", "בהן", "בבית", "הדשן", "עד", "שיותך", "הבשר", "מדסיפא", "בשר", "רישא", "נמי", "בשר", "מידי", "איריא", "סיפא", "בשר", "רישא", "אימורין"]
def paragraph12 : List String := ["תא", "שמע", "דתני", "לוי", "שאירע", "בהן", "פסול", "ביציאתן", "מאי", "לאו", "לינה", "לא", "פסול", "טומאה", "ופסול", "יציאה"]

def words : List String := paragraph11 ++ paragraph12
abbrev compatible70 (late impure exitFault : Bool) := late || impure || exitFault

def inPassage (p : Person) : Bool :=
  if p = «levi-b-sisi» then decide ((words.drop 25).take 1 = ["לוי"]) else
  false

theorem textualCase  :
    (inPassage «levi-b-sisi» = true ∧
     (words.drop 11).take 5 = ["מדסיפא", "בשר", "רישא", "נמי", "בשר"] ∧
     (words.drop 16).take 6 = ["מידי", "איריא", "סיפא", "בשר", "רישא", "אימורין"]) ∧
    (paragraph11.reverse.take 4 = ["אימורין","רישא","בשר","סיפא"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (i e : Bool) :
    (inPassage «levi-b-sisi» = true ∧
     (words.drop 24).take 6 = ["דתני", "לוי", "שאירע", "בהן", "פסול", "ביציאתן"] ∧
     (words.drop 30).take 8 = ["מאי", "לאו", "לינה", "לא", "פסול", "טומאה", "ופסול", "יציאה"]) ∧
    ((compatible70 false i e = true ↔ i = true ∨ e = true) ∧ compatible70 true false false = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases e <;> decide

end Talmud.TwoReadingsOfDisqualificationOnDeparture
