import VerifiedTalmud.Catalog
/-! 2a:11. Retain the conditional particle with the two forms of the substitution verb. The result concerns the legal effect of substitution without inferring permission to perform it. -/
namespace Talmud.TheHeirAndTheRepeatedVerb
open Catalog

def words : List String := ["ור\"מ", "דאמר", "יורש", "ממיר", "מאי", "טעמא", "אמר", "לך", "(ויקרא", "כז,", "י)", "אם", "המר", "ימיר", "לרבו'", "היורש"]

abbrev repeated := (words.drop 11).take 3
abbrev addition := words.drop 14

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 0).take 1 = ["ור\"מ"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 0).take 4 = ["ור\"מ", "דאמר", "יורש", "ממיר"] ∧
     (words.drop 11).take 3 = ["אם", "המר", "ימיר"]) ∧
    (repeated = ["אם","המר","ימיר"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 14).take 2 = ["לרבו'", "היורש"]) ∧
    (addition = ["לרבו'","היורש"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheHeirAndTheRepeatedVerb
