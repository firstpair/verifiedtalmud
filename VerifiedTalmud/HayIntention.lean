import VerifiedTalmud.Catalog

namespace Talmud.HayIntention
open Catalog
set_option autoImplicit false

def annulled (p : Person) (d i e : Prop) := p=«rabbi-yose-b-chalafta» ∧ ((e ↔ (d ∧ ¬i ∨ ¬d ∧ i)))

theorem change (d i e : Prop) (x : annulled «rabbi-yose-b-chalafta» d i e) : annulled «rabbi-yose-b-chalafta» d (¬i) (¬e) ∧ annulled «rabbi-yose-b-chalafta» (¬d) i (¬e) := by
  unfold annulled at *
  grind

theorem swap (d i e : Prop) (x : annulled «rabbi-yose-b-chalafta» d i e) : annulled «rabbi-yose-b-chalafta» (¬d) (¬i) e ∧ ¬annulled «rabbi-yose-b-chalafta» (¬d) (¬i) (¬e) := by
  unfold annulled at *
  grind

end Talmud.HayIntention
