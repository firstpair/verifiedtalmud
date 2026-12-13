import VerifiedTalmud.Catalog

namespace Talmud.HadrianShards
open Catalog
set_option autoImplicit false

def allocation (a b : Person) (x y : Prop) :=
  a = «rabbi-elazar-b-pedat» ∧ b = «rabbi-yochanan-b-napacha» ∧ (x ↔ ¬y)

theorem ruling (x y : Prop)
    (h : allocation «rabbi-elazar-b-pedat» «rabbi-yochanan-b-napacha» x y) :
    ¬(x ∧ y) ∧ (x ∨ y) := by
  unfold allocation at h
  grind

theorem anonymity (x : Prop) :
    ∃ y : Prop, allocation «rabbi-elazar-b-pedat» «rabbi-yochanan-b-napacha» x y ∧ (x ∨ y) := by
  exact ⟨¬x,⟨rfl,rfl,by simp⟩,Classical.em x⟩

def reason (p : Person) (shardRule retained repairRisk : Prop) :=
  p = «rava» ∧ ((shardRule ∧ retained) ∨ repairRisk)

theorem independent_risk (r s : Prop) :
    (reason «rava» True s r ↔ reason «rava» False s r) ↔ (s → r) := by
  unfold reason
  grind

end Talmud.HadrianShards
