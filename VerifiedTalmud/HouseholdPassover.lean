import VerifiedTalmud.Catalog

namespace Talmud.HouseholdPassover
open Catalog
set_option autoImplicit false

inductive Case where | nazir | fat | passover
def report (p : Person) (kind : Case) :=
  match kind with
  | .passover => p = «rabbi-elazar-b-pedat»
  | _ => p = «rabbi-yochanan-b-napacha»

def permitted (p : Person) (k : Case) (dedication aware : Prop) :=
  report p k ∧ (dedication → aware)

theorem shared (d a : Prop) :
    permitted «rabbi-yochanan-b-napacha» .nazir d a ↔ permitted «rabbi-elazar-b-pedat» .passover d a := by
  simp [permitted,report]

theorem mixed (a b : Prop) :
    permitted «rabbi-yochanan-b-napacha» .fat False a ∧ ¬permitted «rabbi-elazar-b-pedat» .passover True b ↔
      ¬b := by
  simp [permitted,report]

end Talmud.HouseholdPassover
