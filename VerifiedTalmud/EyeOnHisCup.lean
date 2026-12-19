import VerifiedTalmud.Catalog
/-! 75a:1. Plain. The whole world. -/
namespace Talmud.EyeOnHisCup
open Catalog

def words : List String := ["עינו", "בכוסו", "עריות", "כולן", "דומות", "עליו", "כמישור", "וחד", "אמר", "כל", "הנותן", "עינו", "בכוסו", "כל", "העולם", "כולו", "דומה", "עליו", "כמישור"]

abbrev plain4653 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 7 = ["עינו", "בכוסו", "עריות", "כולן", "דומות", "עליו", "כמישור"]) ∧
    (plain4653 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 6 = ["כל", "העולם", "כולו", "דומה", "עליו", "כמישור"]) ∧
    (plain4653 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EyeOnHisCup
