import VerifiedTalmud.Catalog

/-!
SOURCE: Megillah 31b:3. Rabbi Ammi’s counterfactual links the watches to the endurance of heaven and earth.
MODEL: Reconstruct the negative conditional for the absence of watches as ruling out both enduring. Separate necessity from any sufficient guarantee.
-/
namespace Talmud.CreationWatchNecessity
open Catalog

def test (v : Person) (u h e : Prop) := v=«rabbi-ammi» ∧ ((¬u → ¬h ∧ ¬e))

theorem criterion (u h e : Prop) (q : test «rabbi-ammi» u h e) (k : h ∨ e) :
    u ∧ test «rabbi-ammi» u False False := by
  simp [test] at * <;> grind

theorem boundary (h e : Prop) :
    test «rabbi-ammi» True h e ∧ test «rabbi-ammi» False h e ↔ ¬h ∧ ¬e := by
  simp [test] at * <;> grind

end Talmud.CreationWatchNecessity
