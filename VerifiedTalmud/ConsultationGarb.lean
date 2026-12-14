import VerifiedTalmud.Catalog

namespace Talmud.ConsultationGarb
open Catalog
set_option autoImplicit false

def roles (p : Person) (h q c : Prop) := p=«ravin» ∧ ((h → c) ∧ (q → c))

theorem shared (h q c : Prop) (x : roles «ravin» h q c) (a : ¬c) : ¬h ∧ ¬q := by
  unfold roles at *
  grind

theorem asymmetric (h q : Prop) : (roles «ravin» h q True ∧ ¬(q → h)) ↔ q ∧ ¬h := by
  unfold roles at *
  grind

end Talmud.ConsultationGarb
