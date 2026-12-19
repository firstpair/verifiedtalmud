import VerifiedTalmud.Catalog
/-! 27a:1. The flag says whether he can. He goes along. -/
namespace Talmud.ReduceBusiness
open Catalog

def words : List String := ["אם", "יכול", "למעט", "בעסקו", "ימעט", "ואם", "לאו", "יגלגל", "עמהן"]

abbrev reduce3585 (able : Bool) : Bool := able

theorem textualCase  :
    ((words.drop 0).take 5 = ["אם", "יכול", "למעט", "בעסקו", "ימעט"]) ∧
    (reduce3585 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 4 = ["ואם", "לאו", "יגלגל", "עמהן"]) ∧
    (reduce3585 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ReduceBusiness
