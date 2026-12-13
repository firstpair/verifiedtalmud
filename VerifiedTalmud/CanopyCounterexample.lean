import VerifiedTalmud.Catalog

namespace Talmud.CanopyCounterexample
open Catalog
set_option autoImplicit false

def analogy (p : Person) (a b c m : Prop) := p=«rav-nahman-b-yitzhak» ∧ (¬a ∧ b ∧ c ∧ ((¬a ∧ b ∧ c) → m))

theorem money (a b c m : Prop) (x : analogy «rav-nahman-b-yitzhak» a b c m) : (b ↔ m) ∧ ¬(c → a) := by
  unfold analogy at *
  grind

theorem restriction (a b c m : Prop) (x : analogy «rav-nahman-b-yitzhak» a b c m) (h : Prop) : (m ∧ h ↔ h) ∧ ¬(m → (m ∧ h)) ↔ ¬h := by
  unfold analogy at *
  grind

end Talmud.CanopyCounterexample
