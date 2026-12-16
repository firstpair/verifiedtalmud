import VerifiedTalmud.Catalog
/-! 90b:18. In the question’s classification edible sinews can be eaten and those remaining are already included among leftovers. On the stated assumption that it is not meat, the question proposes discarding it. Mere persistence until the sixteenth cannot make it leftover meat. -/
namespace Talmud.TheSeparateListingOfPaschalSinews
open Catalog

def words : List String := ["ת\"ש", "העצמות", "והגידים", "והנותר", "ישרפו", "לששה", "עשר", "והוינן", "בה", "הני", "גידי", "מאי", "עבידתייהו", "אי", "גידי", "בשר", "ליכלינהו", "ואי", "דאייתור", "היינו", "נותר", "אלא", "גידי", "צואר", "אי", "לאו", "בשר", "נינהו", "לישדינהו"]

inductive Fate164 where | eat | leftover | discard deriving DecidableEq
open Fate164
abbrev fate164 (meat remains : Bool) := if meat then (if remains then leftover else eat) else discard

theorem textualCase (r : Bool) :
    ((words.drop 1).take 6 = ["העצמות", "והגידים", "והנותר", "ישרפו", "לששה", "עשר"] ∧
     (words.drop 13).take 8 = ["אי", "גידי", "בשר", "ליכלינהו", "ואי", "דאייתור", "היינו", "נותר"]) ∧
    ((fate164 true r = leftover ↔ r = true) ∧ (fate164 true r = eat ↔ r = false)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    ((words.drop 21).take 8 = ["אלא", "גידי", "צואר", "אי", "לאו", "בשר", "נינהו", "לישדינהו"]) ∧
    (fate164 false r = discard ∧ fate164 false r ≠ leftover) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.TheSeparateListingOfPaschalSinews
