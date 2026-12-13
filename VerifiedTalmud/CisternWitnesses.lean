import VerifiedTalmud.Catalog

namespace Talmud.CisternWitnesses
open Catalog
set_option autoImplicit false

def versions (p : Person) (a b c d : Prop) := p=«rav» ∧ ((a ↔ b) ∧ (c ↔ d) ∧ (c ↔ ¬b))

theorem inversion (a b c d : Prop) (x : versions «rav» a b c d) : (d ↔ ¬a) ∧ ¬(a ↔ c) := by
  unfold versions at *
  grind

theorem recover (a d : Prop) : (versions «rav» a True False d ∨ versions «rav» a False True d) ↔ (a ↔ ¬d) := by
  unfold versions at *
  grind

end Talmud.CisternWitnesses
