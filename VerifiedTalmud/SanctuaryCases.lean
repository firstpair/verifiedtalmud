import VerifiedTalmud.Catalog

namespace Talmud.SanctuaryCases
open Catalog
set_option autoImplicit false

def unfit (p : Person) (s g : Prop) := p=«rabbi-akiva» ∨ p=«rabbi-eliezer-b-hyrcanus» ∧ (s ∨ g)

theorem gap (s g : Prop) : unfit «rabbi-akiva» s g ∧ ¬unfit «rabbi-eliezer-b-hyrcanus» s g ↔ ¬s ∧ ¬g := by
  have distinct : «rabbi-akiva» ≠ «rabbi-eliezer-b-hyrcanus» := by decide
  unfold unfit at *
  grind

theorem middle (s g : Prop) : unfit «rabbi-eliezer-b-hyrcanus» s g ∧ ¬s ↔ g ∧ ¬s := by
  have distinct : «rabbi-akiva» ≠ «rabbi-eliezer-b-hyrcanus» := by decide
  unfold unfit at *
  grind

end Talmud.SanctuaryCases
