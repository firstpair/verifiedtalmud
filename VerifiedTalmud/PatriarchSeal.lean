import VerifiedTalmud.Catalog

namespace Talmud.PatriarchSeal
open Catalog
set_option autoImplicit false

def explanations (p : Person) (g f : Prop) := p=«rebbi-abba-b-kahana» ∧ (g ∨ f)

theorem separate (g f : Prop) (x : explanations «rebbi-abba-b-kahana» g f) : (¬explanations «rebbi-abba-b-kahana» g False ↔ f ∧ ¬g) := by
  unfold explanations at *
  grind

theorem uncertain (f : Prop) : (explanations «rebbi-abba-b-kahana» True f ∧ explanations «rebbi-abba-b-kahana» False f) ↔ f := by
  unfold explanations at *
  grind

end Talmud.PatriarchSeal
