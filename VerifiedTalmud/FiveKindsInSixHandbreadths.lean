import VerifiedTalmud.Catalog
/-! 85a:1. Fix the prescribed six-handbreadth bed and its five positions. Taking the Sages’ tradition as a premise, any drawing of nourishment between positions would force them to coincide. If all nourishment relations are confined to a single position, no distinct pair competes in the stated sense. This assumes the same arrangement throughout. -/
namespace Talmud.FiveKindsInSixHandbreadths
open Catalog

def words : List String := ["וקים", "להו", "לרבנן", "דחמשא", "בשיתא", "לא", "ינקי", "מהדדי"]

abbrev separate859 (draws : Fin 5 → Fin 5 → Prop) := ∀ i j, i ≠ j → ¬ draws i j

theorem textualCase (draws : Fin 5 → Fin 5 → Prop) :
    ((words.drop 3).take 5 = ["דחמשא", "בשיתא", "לא", "ינקי", "מהדדי"]) ∧
    (separate859 draws → ∀ i j, draws i j → i = j) := by
  refine ⟨by decide, ?_⟩
  intro h i j hd
  exact Classical.byContradiction (fun ne => h i j ne hd)

theorem consequence (draws : Fin 5 → Fin 5 → Prop) :
    ((words.drop 0).take 8 = ["וקים", "להו", "לרבנן", "דחמשא", "בשיתא", "לא", "ינקי", "מהדדי"]) ∧
    ((∀ i j, draws i j → i = j) → separate859 draws) := by
  refine ⟨by decide, ?_⟩
  exact fun h i j ne hd => ne (h i j hd)

end Talmud.FiveKindsInSixHandbreadths
