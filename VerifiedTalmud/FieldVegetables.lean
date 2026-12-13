import VerifiedTalmud.Catalog

namespace Talmud.FieldVegetables
open Catalog
set_option autoImplicit false

/- The baseline vow excludes the qualified name. Keep the
   endive comparison as a claim of equal treatment across years. -/
def scope (via reformer : Person) (seventh imports restricted : Prop) :=
  via = «rebbi-crispus» ∧ reformer = «rabi» ∧
    (restricted ↔ seventh ∧ ¬imports)

theorem policy_change (s a b : Prop)
    (pre : scope «rebbi-crispus» «rabi» s False a)
    (post : scope «rebbi-crispus» «rabi» s True b) :
    (a ∧ ¬b ↔ s) ∧ (b → a) := by
  unfold scope at pre post
  grind

theorem annual_difference (i a b : Prop)
    (x : scope «rebbi-crispus» «rabi» True i a)
    (y : scope «rebbi-crispus» «rabi» False i b) :
    (a ↔ b) ↔ i := by
  unfold scope at x y
  grind

theorem same_years (baseline : Prop) :
    ∃ endive : Bool → Prop, (endive true ↔ endive false) ∧ (endive false ↔ baseline) :=
  ⟨fun _ => baseline,Iff.rfl,Iff.rfl⟩

end Talmud.FieldVegetables
