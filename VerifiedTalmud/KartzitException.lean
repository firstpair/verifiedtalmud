import VerifiedTalmud.Catalog

namespace Talmud.KartzitException
open Catalog
set_option autoImplicit false

def omission (p : Person) (s l o : Prop) := p=«rebbi-daniel-b-rav-qatina» ∧ (((¬s ∧ ¬l) → o) ∧ ¬o)

theorem forced (s l o : Prop) (h : omission «rebbi-daniel-b-rav-qatina» s l o) (k : ¬l) : s := by
  unfold omission at *
  grind

theorem tenable (s l : Prop) : omission «rebbi-daniel-b-rav-qatina» s l False ↔ (s ∨ l) := by
  unfold omission at *
  grind

end Talmud.KartzitException
