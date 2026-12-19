import VerifiedTalmud.Catalog
/-! 78b:7. Implicitly earmarked. Not intended for other use. -/
namespace Talmud.PurimCharityCondition
open Catalog

def words : List String := ["דלמא", "התם", "נמי", "דאדעתא", "דפורים", "הוא", "דיהיב", "ליה", "אדעתא", "דמידי", "אחרינא", "לא", "יהיב", "ליה"]

abbrev restricted4435 (explicitPurpose : Bool) : Bool := explicitPurpose

theorem textualCase  :
    ((words.drop 3).take 5 = ["דאדעתא", "דפורים", "הוא", "דיהיב", "ליה"]) ∧
    (restricted4435 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 6 = ["אדעתא", "דמידי", "אחרינא", "לא", "יהיב", "ליה"]) ∧
    (restricted4435 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PurimCharityCondition
