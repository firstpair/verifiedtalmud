import VerifiedTalmud.Catalog

namespace Talmud.OliveBerryDuty
open Catalog
set_option autoImplicit false

def coversBoth (p : Person) (rule : Prop → Prop) :=
  p = «rabbi-yonah» ∧ rule True ∧ rule False

theorem noFilter :
    ¬coversBoth «rabbi-yonah» (fun berries => berries) ∧
    ¬coversBoth «rabbi-yonah» (fun berries => ¬berries) := by
  unfold coversBoth at *
  grind

theorem constant (r : Prop → Prop) (h : coversBoth «rabbi-yonah» r) (b : Prop) : r b := by
  by_cases x : b
  · rw [eq_true x]
    exact h.2.1
  · rw [eq_false x]
    exact h.2.2

end Talmud.OliveBerryDuty
