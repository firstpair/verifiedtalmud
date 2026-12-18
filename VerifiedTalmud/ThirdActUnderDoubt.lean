import VerifiedTalmud.Catalog
/-! 51a:4. The flag says whether he doubts the earlier act; then the third act could never take effect. Nothing after it counts; the flag says whether intercourse came first. -/
namespace Talmud.ThirdActUnderDoubt
open Catalog

def words : List String := ["ואי", "מספקא", "ליה", "לר\"ג", "תהוי", "כביאה", "דלכתחלה", "ותקני", "דהא", "תנן", "הבעילה", "בזמן", "שהיא", "בתחלה", "אין", "אחריה", "כלום"]

abbrev thirdEffective2441 (uncertain : Bool) : Bool := !uncertain
abbrev afterCounts2441 (intercourseFirst : Bool) : Bool := !intercourseFirst

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 2).take 2 = ["ליה", "לר\"ג"]) else
  false

theorem textualCase  :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 0).take 8 = ["ואי", "מספקא", "ליה", "לר\"ג", "תהוי", "כביאה", "דלכתחלה", "ותקני"]) ∧
    (thirdEffective2441 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 10).take 7 = ["הבעילה", "בזמן", "שהיא", "בתחלה", "אין", "אחריה", "כלום"]) ∧
    (afterCounts2441 true = false ∧ afterCounts2441 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThirdActUnderDoubt
