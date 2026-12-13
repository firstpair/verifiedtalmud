import VerifiedTalmud.Catalog

namespace Talmud.WaterComparison
open Catalog
set_option autoImplicit false

def selection (p : Person) (o l b : Prop) := p=«rav-ashi» ∧ ((o → b) ∧ (l → ¬b))

theorem conflict (o l b : Prop) (x : selection «rav-ashi» o l b) : ¬(o ∧ l) ∧ (l → ¬o) := by
  unfold selection at *
  grind

theorem determination (o l b : Prop) (a : o ∨ l) : selection «rav-ashi» o l b ↔ ((b ↔ o) ∧ (b ↔ ¬l)) := by
  unfold selection at *
  grind

end Talmud.WaterComparison
