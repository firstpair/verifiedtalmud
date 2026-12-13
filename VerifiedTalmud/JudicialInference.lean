import VerifiedTalmud.Catalog

namespace Talmud.JudicialInference
open Catalog
set_option autoImplicit false

def consistent (p : Person) (h r t : Prop) := p=«rabbi-akiva» ∧ ((¬h → t) ∧ (r → ¬t))

theorem tension (h r : Prop) : (¬ consistent «rabbi-akiva» h r True ∧ ¬ consistent «rabbi-akiva» h r False) ↔ ¬h ∧ r := by
  unfold consistent at *
  grind

theorem distinction (h r t : Prop) (x : consistent «rabbi-akiva» h r t) (y : ¬h) : t ∧ ¬r := by
  unfold consistent at *
  grind

end Talmud.JudicialInference
