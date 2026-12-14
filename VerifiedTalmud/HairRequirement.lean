import VerifiedTalmud.Catalog

namespace Talmud.HairRequirement
open Catalog
set_option autoImplicit false

def interpretation (p : Person) (h r : Prop) := p=«rabbi-avina» ∧ (r ↔ ¬h)

theorem schools (h r : Prop) (x : interpretation «rabbi-avina» h r) : (interpretation «rabbi-avina» (¬h) (¬r)) ∧ ¬(interpretation «rabbi-avina» (¬h) r) := by
  unfold interpretation at *
  grind

theorem meaning (h r : Prop) (x : interpretation «rabbi-avina» h r) (k : r) : ¬h ∧ ¬(h ↔ r) := by
  unfold interpretation at *
  grind

end Talmud.HairRequirement
