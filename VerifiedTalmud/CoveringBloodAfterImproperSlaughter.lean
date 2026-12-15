import VerifiedTalmud.Catalog
/-! 85a:18. The first flag marks an ineffective slaughter, the second Rabbi Meir’s view. By the verbal analogy of “spilling” with slaughter outside the Temple, he must cover even then. An unfit slaughter is called slaughter here as there, so for Rabbi Meir the duty depends only on his view. -/
namespace Talmud.CoveringBloodAfterImproperSlaughter
open Catalog

def words : List String := ["מאי", "טעמא", "דר'", "מאיר", "בכסוי", "הדם", "אמר", "ר'", "שמעון", "בן", "לקיש", "גמר", "שפיכה", "שפיכה", "משחוטי", "חוץ", "מה", "להלן", "שחיטה", "שאינה", "ראויה", "שמה", "שחיטה", "אף", "כאן", "שחיטה", "שאינה", "ראויה", "שמה", "שחיטה"]

abbrev mustCover (improperSlaughter meirView : Bool) : Bool := meirView || !improperSlaughter

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 3).take 1 = ["מאיר"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 8).take 3 = ["שמעון", "בן", "לקיש"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 11).take 5 = ["גמר", "שפיכה", "שפיכה", "משחוטי", "חוץ"]) ∧
    (mustCover i true = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 23).take 7 = ["אף", "כאן", "שחיטה", "שאינה", "ראויה", "שמה", "שחיטה"]) ∧
    (mustCover true m = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.CoveringBloodAfterImproperSlaughter
