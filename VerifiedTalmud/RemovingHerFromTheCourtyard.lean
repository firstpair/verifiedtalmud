import VerifiedTalmud.Catalog
/-! 20b:10. Hold fixed the feared death. With no independent explanation, this argument for removal depends on excluding a corpse from the Levite camp. The Gemara immediately questions that premise. The next baraita permits a corpse there. Abaye supplies another concern. With the exclusion denied, an independent reason can still account for the instruction. -/
namespace Talmud.RemovingHerFromTheCourtyard
open Catalog

def words : List String := ["והם", "אומרים", "הוציאוה", "וכו'", "מ\"ט", "דדילמא", "מתה", "למימרא", "דמת", "אסור", "במחנה", "לויה"]

abbrev reason900 (deathRisk corpseBar other : Bool) := (deathRisk && corpseBar) || other

theorem textualCase (bar : Bool) :
    ((words.drop 4).take 3 = ["מ\"ט", "דדילמא", "מתה"]) ∧
    (reason900 true bar false = true ↔ bar = true) := by
  refine ⟨by decide, ?_⟩
  cases bar <;> decide

theorem consequence (risk : Bool) :
    ((words.drop 7).take 5 = ["למימרא", "דמת", "אסור", "במחנה", "לויה"]) ∧
    (reason900 risk false true = true ∧ reason900 risk false false = false) := by
  refine ⟨by decide, ?_⟩
  cases risk <;> decide

end Talmud.RemovingHerFromTheCourtyard
