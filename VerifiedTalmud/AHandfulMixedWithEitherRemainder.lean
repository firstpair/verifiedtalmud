import VerifiedTalmud.Catalog
/-! 23a:14. Compare initial permission and discharge of the owner’s obligation at the same stage in the two mixtures. The second coordinate records discharge by this burning alone, with other conditions fixed. -/
namespace Talmud.AHandfulMixedWithEitherRemainder
open Catalog

def words : List String := ["נתערב", "קומצה", "בשיריה", "או", "בשיריה", "של", "חבירתה", "לא", "יקטיר", "ואם", "הקטיר", "עולה", "לבעלים:"]

inductive Source where | own | another deriving DecidableEq
abbrev resultOf (source : Source) (burned : Bool) := match source with | .own | .another => (false, burned)

theorem textualCase (b : Bool) :
    ((words.drop 0).take 7 = ["נתערב", "קומצה", "בשיריה", "או", "בשיריה", "של", "חבירתה"]) ∧
    (resultOf .own b = resultOf .another b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (s : Source) :
    ((words.drop 7).take 6 = ["לא", "יקטיר", "ואם", "הקטיר", "עולה", "לבעלים:"]) ∧
    (resultOf s true = (false,true) ∧ resultOf s false = (false,false)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.AHandfulMixedWithEitherRemainder
