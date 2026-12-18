import VerifiedTalmud.Catalog
/-! 68a:1. The flag says whether he said “and all its accompaniments”. All are sold. -/
namespace Talmud.BathhouseAndAllItsAccompaniments
open Catalog

def words : List String := ["בימות", "החמה", "ובימות", "הגשמים", "ולא", "בית", "כינוס", "העצים", "ואם", "אמר", "לו", "בית", "המרחץ", "וכל", "תשמישיו", "אני", "מוכר", "לך", "כולן", "מכורין"]

abbrev included3059 (allAccompaniments : Bool) : Bool := allAccompaniments

theorem textualCase  :
    ((words.drop 4).take 4 = ["ולא", "בית", "כינוס", "העצים"]) ∧
    (included3059 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 12 = ["ואם", "אמר", "לו", "בית", "המרחץ", "וכל", "תשמישיו", "אני", "מוכר", "לך", "כולן", "מכורין"]) ∧
    (included3059 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BathhouseAndAllItsAccompaniments
