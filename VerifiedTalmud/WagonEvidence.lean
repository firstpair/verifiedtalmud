import VerifiedTalmud.Catalog

namespace Talmud.WagonEvidence
open Catalog
set_option autoImplicit false

def inference (p : Person) (l a c : Prop) := p=«shmuel-(amora)» ∧ ((l → a) ∧ (c → l))

theorem seated (l a c : Prop) (x : inference «shmuel-(amora)» l a c) (y : ¬a) : ¬l ∧ ¬c := by
  unfold inference at *
  grind

theorem counter (l a c : Prop) (x : inference «shmuel-(amora)» l a c) (y : c) : a ∧ l := by
  unfold inference at *
  grind

end Talmud.WagonEvidence
