import VerifiedTalmud.Catalog

namespace Talmud.TwoGrounds
open Catalog
set_option autoImplicit false

/- Two dimensions of the proposed inference. True means personal
   rather than household, and optional rather than required purpose. -/
def data (via : Person) (delay : Bool → Bool → Prop) :=
  via = «rabi» ∧ delay true false ∧ delay false true

theorem first_alone :
    ∃ D : Bool → Bool → Prop, D true false ∧ ¬D false true ∧ ¬data «rabi» D :=
  ⟨fun _ optional => optional = false,rfl,by decide,fun h => Bool.noConfusion h.2.2⟩

theorem second_alone :
    ∃ D : Bool → Bool → Prop, D false true ∧ ¬D true false ∧ ¬data «rabi» D :=
  ⟨fun personal _ => personal = false,rfl,by decide,fun h => Bool.noConfusion h.2.1⟩

theorem extra_bridge (p : Prop) :
    ∃ D, data «rabi» D ∧ (D true true ↔ p) := by
  refine ⟨fun a b => a ≠ b ∨ p,?_⟩
  simp [data]

end Talmud.TwoGrounds
