import VerifiedTalmud.Catalog

namespace Talmud.PreferredShaving
open Catalog
set_option autoImplicit false

inductive Offering where
  | purification | elevation | peace
  deriving DecidableEq

def preferred (p : Person) (x : Offering) :=
  (p = «rabbi-yehudah-b-ilai» ∧ x = .peace) ∨ (p = «rabbi-elazar-b-shamua» ∧ x = .purification)

theorem exceptional (x : Offering) :
    ¬preferred «rabbi-yehudah-b-ilai» x ∧ ¬preferred «rabbi-elazar-b-shamua» x ↔ x = .elevation := by
  cases x <;> simp [preferred, show «rabbi-yehudah-b-ilai» ≠ «rabbi-elazar-b-shamua» by decide,
    show «rabbi-elazar-b-shamua» ≠ «rabbi-yehudah-b-ilai» by decide]

theorem priority_conflict (x : Offering) :
    ¬(preferred «rabbi-yehudah-b-ilai» x ∧ preferred «rabbi-elazar-b-shamua» x) := by
  simp [preferred, show «rabbi-yehudah-b-ilai» ≠ «rabbi-elazar-b-shamua» by decide,
    show «rabbi-elazar-b-shamua» ≠ «rabbi-yehudah-b-ilai» by decide]
  grind

def afterFact (p : Person) (x : Offering) :=
  p = «rabbi-yehoshua-b-levi» ∧ (x = .purification ∨ x = .elevation ∨ x = .peace)

theorem counterexample :
    ∃ x, afterFact «rabbi-yehoshua-b-levi» x ∧
      ¬preferred «rabbi-yehudah-b-ilai» x ∧ ¬preferred «rabbi-elazar-b-shamua» x :=
  ⟨.elevation, ⟨rfl,Or.inr (Or.inl rfl)⟩, (exceptional _).mpr rfl⟩

end Talmud.PreferredShaving
