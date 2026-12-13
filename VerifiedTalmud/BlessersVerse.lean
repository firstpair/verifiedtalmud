import VerifiedTalmud.Catalog

namespace Talmud.BlessersVerse
open Catalog
set_option autoImplicit false

def blessing (p : Person) (v a : Prop) := (p=«rabbi-yishmael-b-elisha» ∧ v) ∨ (p=«rabbi-akiva» ∧ a)

theorem both (v a : Prop) : (blessing «rabbi-yishmael-b-elisha» v a ∧ blessing «rabbi-akiva» v a) ↔ v ∧ a := by
  have distinct : «rabbi-yishmael-b-elisha» ≠ «rabbi-akiva» := by decide
  unfold blessing at *
  grind

theorem independent (v a : Prop) : (blessing «rabbi-yishmael-b-elisha» v a ∧ ¬ blessing «rabbi-akiva» v a) ↔ v ∧ ¬a := by
  have distinct : «rabbi-yishmael-b-elisha» ≠ «rabbi-akiva» := by decide
  unfold blessing at *
  grind

end Talmud.BlessersVerse
