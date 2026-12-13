import VerifiedTalmud.Catalog

namespace Talmud.MorningStatus
open Catalog
set_option autoImplicit false

def analogy (p : Person) (h c : Prop) := p=«shmuel-(amora)» ∧ h ∧ c

theorem challenge (h c : Prop) (a : c) : ¬analogy «shmuel-(amora)» h c ↔ ¬h := by
  unfold analogy at *
  grind

theorem separate (h c : Prop) (x : analogy «shmuel-(amora)» h c) : c ∧ ¬analogy «shmuel-(amora)» (¬h) c ∧ ¬analogy «shmuel-(amora)» h False := by
  unfold analogy at *
  grind

end Talmud.MorningStatus
