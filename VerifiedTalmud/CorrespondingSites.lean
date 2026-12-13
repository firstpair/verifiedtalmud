import VerifiedTalmud.Catalog

namespace Talmud.CorrespondingSites
open Catalog
set_option autoImplicit false

def transfer (p : Person) (a b : Prop) := p=«shmuel-(amora)» ∧ (a → b)

theorem noReverse (a b : Prop) : (transfer «shmuel-(amora)» a b ∧ ¬ transfer «shmuel-(amora)» b a) ↔ ¬a ∧ b := by
  unfold transfer at *
  grind

theorem insufficient (a b q c : Prop) (x : transfer «shmuel-(amora)» a b) (h : a) : ((b ∧ q) ∧ ¬ (b ∧ c)) ↔ q ∧ ¬c := by
  unfold transfer at *
  grind

end Talmud.CorrespondingSites
