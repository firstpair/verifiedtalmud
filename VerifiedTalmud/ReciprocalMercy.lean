import VerifiedTalmud.Catalog

namespace Talmud.ReciprocalMercy
open Catalog
set_option autoImplicit false

def compassion (p : Person) (h r : Prop) := p=«rabban-gamliel-b-rabbi-(iii)» ∧ ((h → r) ∧ (¬h → ¬r))

theorem infer (h r : Prop) (x : compassion «rabban-gamliel-b-rabbi-(iii)» h r) : (r → h) ∧ (¬r → ¬h) := by
  unfold compassion at *
  grind

theorem asymmetry (h r : Prop) (x : compassion «rabban-gamliel-b-rabbi-(iii)» h r) : ¬compassion «rabban-gamliel-b-rabbi-(iii)» (¬h) r ∧ compassion «rabban-gamliel-b-rabbi-(iii)» (¬h) (¬r) := by
  unfold compassion at *
  by_cases a : h <;> grind

end Talmud.ReciprocalMercy
