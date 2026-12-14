import VerifiedTalmud.Catalog
/-! 104a:3. No: the hide goes to the priests only together with accepted flesh. The first flag says the flesh was disqualified before the sprinkling, the second that the hide is with the flesh. The flesh was accepted for a moment, so the priest flays it and the hide goes to the priests; a flaw before the sprinkling makes the hide like the flesh, burned. -/
namespace Talmud.BloodAndTheHide
open Catalog

def words : List String := ["רבי", "אלעזר", "בר\"ש", "אומר", "אין", "הדם", "מרצה", "על", "העור", "בפני", "עצמו", "וכשהוא", "עם", "הבשר", "נולד", "בו", "פסול", "קודם", "זריקה", "הרי", "הוא", "כיוצא", "בו", "אחר", "זריקה", "הורצה", "בשר", "שעה", "אחת", "יפשיטנו", "ועורו", "לכהנים"]

abbrev hideToPriests (flawBeforeSprinkling withFlesh : Bool) : Bool := withFlesh && !flawBeforeSprinkling

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shimon» then decide ((words.drop 0).take 4 = ["רבי", "אלעזר", "בר\"ש", "אומר"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 4).take 7 = ["אין", "הדם", "מרצה", "על", "העור", "בפני", "עצמו"]) ∧
    (hideToPriests f false = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 23).take 9 = ["אחר", "זריקה", "הורצה", "בשר", "שעה", "אחת", "יפשיטנו", "ועורו", "לכהנים"]) ∧
    (hideToPriests false true = true ∧ hideToPriests true w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.BloodAndTheHide
