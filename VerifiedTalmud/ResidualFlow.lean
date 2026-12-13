import VerifiedTalmud.Catalog
/-! SOURCE Zevachim 64b:6–9. MODELING Distinguish the initial location, the endpoint and an optional second action. Rava reads the remaining flow as automatic. -/
namespace Talmud.ResidualFlow
open Catalog

inductive Zone where | upper | lower
open Zone
def reaches (z : Zone) (move : Prop) := z = lower ∨ move
def reading (p : Person) (z : Zone) (move : Prop) := p = «rava» ∧ reaches z move ∧ ¬move
theorem location (z : Zone) (m : Prop) : reading «rava» z m ↔ z = lower ∧ ¬m := by
  simp only [reading,reaches,true_and]
  grind
theorem weak (z : Zone) : ∃ m, reaches z m := ⟨True,Or.inr trivial⟩
theorem split : reaches upper True ∧ ¬reading «rava» upper True := by simp [reaches,reading]

end Talmud.ResidualFlow
