import VerifiedTalmud.Catalog

namespace Talmud.WeightPreparationBoundary
open Catalog
set_option autoImplicit false

def elapsed (p : Person) (a b t : Nat) (v r : Prop) := p=«rav-ashi» ∧ (a≤b ∧ (v ↔ a≤t) ∧ (r ↔ b≤t))

theorem separate (a b t : Nat) (v r : Prop) (x : elapsed «rav-ashi» a b t v r) : (v ∧ ¬r ↔ a≤t ∧ t<b) ∧ (r → v) := by
  unfold elapsed at *
  grind

theorem delay (a b : Nat) (v r : Prop) (x : elapsed «rav-ashi» a b a v r) : (¬(r ↔ v) ↔ a<b) := by
  unfold elapsed at *
  grind

end Talmud.WeightPreparationBoundary
