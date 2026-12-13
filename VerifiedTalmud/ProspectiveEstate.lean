import VerifiedTalmud.Catalog

namespace Talmud.ProspectiveEstate
open Catalog
set_option autoImplicit false

def evidence (father son : Person) (maternal dedicated : Prop) :=
  father = «elazar» ∧ son = «pinchas» ∧ (maternal ∨ dedicated)

theorem alternative (m : Prop) :
    evidence «elazar» «pinchas» m False ↔ m := by
  simp [evidence]

theorem indispensable (d : Prop) :
    (∀ m, evidence «elazar» «pinchas» m d → m) ↔ ¬d := by
  constructor
  · intro h d'
    exact h False ⟨rfl,rfl,.inr d'⟩
  · unfold evidence
    grind

end Talmud.ProspectiveEstate
