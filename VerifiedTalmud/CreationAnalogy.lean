import VerifiedTalmud.Catalog

namespace Talmud.CreationAnalogy
open Catalog
set_option autoImplicit false

def comparison (p : Person) (m n : Prop) := p=«abba-shaul» ∧ (m ∧ n)

theorem breaks (m n : Prop) (x : comparison «abba-shaul» m n) (same : Prop) (link : same → (m ↔ ¬n)) : ¬same ∧ ¬(m → ¬n) := by
  unfold comparison at *
  grind

theorem independent (m n : Prop) (h : comparison «abba-shaul» m n) (f : Prop → Prop) (y : f m ↔ n) (z : f (¬m) ↔ n) : ∀ u, f u := by
  intro u
  by_cases v : u
  · rw [propext (show u ↔ m from ⟨fun _ => h.2.1, fun _ => v⟩)]
    exact y.mpr h.2.2
  · rw [propext (show u ↔ ¬m from ⟨fun w => False.elim (v w), fun w => False.elim (w h.2.1)⟩)]
    exact z.mpr h.2.2

end Talmud.CreationAnalogy
