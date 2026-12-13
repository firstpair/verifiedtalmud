import VerifiedTalmud.Catalog

namespace Talmud.SmoothedClasses
open Catalog
set_option autoImplicit false

def compatible (p : Person) (a b : Prop) := p=«rabbi-yose-b-chalafta» ∧ (a ↔ b)

theorem chain (a b c : Prop) (x : compatible «rabbi-yose-b-chalafta» a b) (y : compatible «rabbi-yose-b-chalafta» b c) : compatible «rabbi-yose-b-chalafta» a c := by
  unfold compatible at *
  grind

theorem obstruction (a b c : Prop) (x : ¬ compatible «rabbi-yose-b-chalafta» a c) : (compatible «rabbi-yose-b-chalafta» a b ↔ ¬ compatible «rabbi-yose-b-chalafta» b c) := by
  unfold compatible at *
  grind

end Talmud.SmoothedClasses
