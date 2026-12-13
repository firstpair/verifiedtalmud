import VerifiedTalmud.Catalog

namespace Talmud.OfferingCycle
open Catalog
set_option autoImplicit false

def transfer (p : Person) (i n : Prop) := p=«rebbi-samuel-the-brother-of-rebbi-berekhiah» ∧ ((i → n))

theorem objection (i n : Prop) (h : transfer «rebbi-samuel-the-brother-of-rebbi-berekhiah» i n) (x : i) : n ∧ ¬transfer «rebbi-samuel-the-brother-of-rebbi-berekhiah» i False := by
  unfold transfer at *
  grind

theorem reply (i n : Prop) (x : i) (y : ¬n) (e : Prop) : (i ∧ ¬e → n) ↔ (e ∧ ¬transfer «rebbi-samuel-the-brother-of-rebbi-berekhiah» i n) := by
  unfold transfer at *
  grind

end Talmud.OfferingCycle
