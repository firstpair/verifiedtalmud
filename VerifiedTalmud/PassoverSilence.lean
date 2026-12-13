import VerifiedTalmud.Catalog

namespace Talmud.PassoverSilence
open Catalog
set_option autoImplicit false

def transfer (p : Person) (e s : Prop) := p=«rebbi-abun-b-rebbi-hiyya» ∧ (e ∧ s)

theorem premise (e s : Prop) (x : e) : ¬transfer «rebbi-abun-b-rebbi-hiyya» e s ↔ ¬s := by
  unfold transfer at *
  grind

theorem challenge (e f s : Prop) (h : transfer «rebbi-abun-b-rebbi-hiyya» e s) (k : ¬transfer «rebbi-abun-b-rebbi-hiyya» f s) : e ∧ ¬f := by
  unfold transfer at *
  grind

end Talmud.PassoverSilence
