import VerifiedTalmud.Catalog
/-! 52a:13–14. Each flag records whether the obligation holds at the outset and at the end. The flag records that her husband knew of her captivity before he died. -/
namespace Talmud.BeginningOrEndOfVow
open Catalog

def paragraph13 : List String := ["רבי", "אליעזר", "אזיל", "בתר", "מעיקרא", "ורבי", "יהושע", "אזיל", "בתר", "בסוף:"]
def paragraph14 : List String := ["נשבית", "חייב", "לפדותה", "וכו':", "ת\"ר", "נשבית", "בחיי", "בעלה", "ואח\"כ", "מת", "בעלה", "הכיר", "בה", "בעלה", "יורשין", "חייבין", "לפדותה", "לא", "הכיר", "בה", "בעלה", "אין", "יורשין", "חייבין", "לפדותה"]

def words : List String := paragraph13 ++ paragraph14
abbrev eliezerView (start fin : Bool) := start
abbrev yehoshuaView (start fin : Bool) := fin
abbrev heirsRedeem (knew : Bool) := knew

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 0).take 3 = ["רבי", "אליעזר", "אזיל"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 5).take 3 = ["ורבי", "יהושע", "אזיל"]) else
  false

theorem textualCase (s f : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 0).take 10 = ["רבי", "אליעזר", "אזיל", "בתר", "מעיקרא", "ורבי", "יהושע", "אזיל", "בתר", "בסוף:"]) ∧
    (eliezerView s f ≠ yehoshuaView s f ↔ s ≠ f) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases f <;> decide

theorem consequence (k : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 21).take 6 = ["הכיר", "בה", "בעלה", "יורשין", "חייבין", "לפדותה"] ∧
     (words.drop 27).take 8 = ["לא", "הכיר", "בה", "בעלה", "אין", "יורשין", "חייבין", "לפדותה"]) ∧
    (heirsRedeem k = true ↔ k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.BeginningOrEndOfVow
