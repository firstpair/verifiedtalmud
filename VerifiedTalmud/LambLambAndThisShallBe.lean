import VerifiedTalmud.Catalog
/-! 62b:7. The repetition “lamb, lamb”; the flag says whether the question is the remaining laws. For the rest of the leper’s rites. -/
namespace Talmud.LambLambAndThisShallBe
open Catalog

def words : List String := ["והשתא", "דרבי", "רחמנא", "כבש", "כבש", "תהיה", "למה", "לי", "לשאר", "הויתו", "של", "מצורע"]

abbrev source2436 (rest : Bool) : String := if rest then "this shall be" else "lamb, lamb"

theorem textualCase  :
    ((words.drop 0).take 5 = ["והשתא", "דרבי", "רחמנא", "כבש", "כבש"]) ∧
    (source2436 false = "lamb, lamb") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 7 = ["תהיה", "למה", "לי", "לשאר", "הויתו", "של", "מצורע"]) ∧
    (source2436 true = "this shall be") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LambLambAndThisShallBe
