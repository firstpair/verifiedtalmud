import VerifiedTalmud.Catalog

namespace Talmud.SeparatePreparations
open Catalog
set_option autoImplicit false

def split (p : Person) (b c i : Prop) := p=«abaye» ∧ (b ∧ c ∧ ¬i)

theorem indispensable (b c i : Prop) (x : split «abaye» b c i) : ¬split «abaye» i c b ∧ ¬split «abaye» b i c := by
  unfold split at *
  grind

theorem aggregate (b c : Prop) : (split «abaye» b c False ↔ b ∧ c) ∧ ¬split «abaye» (b ∨ c) (b ∨ c) (b ∨ c) := by
  unfold split at *
  grind

end Talmud.SeparatePreparations
