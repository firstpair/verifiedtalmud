import VerifiedTalmud.Catalog
/-! 32a:1. The question on 31b concerns resuming at the Shabbat morning endpoint. Reversing the two attributions changes which practice the name denotes. True denotes resumption at that endpoint. The explicit description is invariant under an exchange of attributions. -/
namespace Talmud.WhyZeiraSpellsOutTheReadingRule
open Catalog

def words : List String := ["משום", "דאפכי", "להו"]

abbrev byName438 (reversed : Bool) := !reversed
abbrev explicit438 (_reversed : Bool) := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["משום", "דאפכי", "להו"]) ∧
    (byName438 true ≠ byName438 false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    ((words.drop 0).take 3 = ["משום", "דאפכי", "להו"]) ∧
    (explicit438 r = explicit438 (!r)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.WhyZeiraSpellsOutTheReadingRule
