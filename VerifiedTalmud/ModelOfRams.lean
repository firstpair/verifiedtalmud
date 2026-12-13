import VerifiedTalmud.Catalog

namespace Talmud.ModelOfRams
open Catalog
set_option autoImplicit false

def criterion (p : Person) (v l a : Prop) := p=«rabbi-eliezer-b-hyrcanus» ∧ (v ∧ l ∨ ¬v ∧ a)

theorem difference (l a : Prop) : (criterion «rabbi-eliezer-b-hyrcanus» True l a ∧ ¬ criterion «rabbi-eliezer-b-hyrcanus» False l a) ↔ l ∧ ¬a := by
  unfold criterion at *
  grind

theorem inclusion (l a : Prop) (h : a → l) : (criterion «rabbi-eliezer-b-hyrcanus» False l a → criterion «rabbi-eliezer-b-hyrcanus» True l a) ∧ ((criterion «rabbi-eliezer-b-hyrcanus» True l a ↔ criterion «rabbi-eliezer-b-hyrcanus» False l a) ↔ (l → a)) := by
  unfold criterion at *
  grind

end Talmud.ModelOfRams
