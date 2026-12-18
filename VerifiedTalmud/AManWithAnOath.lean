import VerifiedTalmud.Catalog
/-! 26a:16. The flag says whether he was coerced. The Gemara asks for one. -/
namespace Talmud.AManWithAnOath
open Catalog

def words : List String := ["אמר", "מר", "האדם", "בשבועה", "פרט", "לאנוס", "היכי", "דמי"]

abbrev liable2576 (coerced : Bool) : Bool := !coerced

theorem textualCase  :
    ((words.drop 2).take 4 = ["האדם", "בשבועה", "פרט", "לאנוס"]) ∧
    (liable2576 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 2 = ["היכי", "דמי"]) ∧
    (liable2576 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AManWithAnOath
