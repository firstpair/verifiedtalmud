import VerifiedTalmud.Catalog
/-! 32a:10. The flag says whether the minority is feared. Ours too. -/
namespace Talmud.OurGirlsToo
open Catalog

def words : List String := ["אי", "הכי", "דידן", "נמי"]

abbrev concern3023 (minorityFeared : Bool) : Bool := minorityFeared

theorem textualCase  :
    ((words.drop 0).take 2 = ["אי", "הכי"]) ∧
    (concern3023 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 2 = ["דידן", "נמי"]) ∧
    (concern3023 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OurGirlsToo
