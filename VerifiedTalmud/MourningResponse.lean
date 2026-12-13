import VerifiedTalmud.Catalog

namespace Talmud.MourningResponse
open Catalog
set_option autoImplicit false

def condolence (p : Person) (u a t : Prop) := p=«rabbi-eliezer-b-hyrcanus» ∧ ((a → u) ∧ ¬u ∧ t)

theorem contrast (u a t : Prop) (x : condolence «rabbi-eliezer-b-hyrcanus» u a t) : ¬a ∧ ¬(t → a) := by
  unfold condolence at *
  grind

theorem premise (u a : Prop) : (condolence «rabbi-eliezer-b-hyrcanus» u a True ∨ condolence «rabbi-eliezer-b-hyrcanus» u a False) ↔ ¬u ∧ ¬a := by
  unfold condolence at *
  grind

end Talmud.MourningResponse
