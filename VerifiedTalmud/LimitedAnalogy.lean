import VerifiedTalmud.Catalog

namespace Talmud.LimitedAnalogy
open Catalog

/- SOURCE: Niddah 38b:9–12.
MODELING: Eliezer’s dayyo objection bounds a proposed inference by what its precedent actually exempts. The precedent relieves ziva, leaving menstrual impurity in place. Variables are requested exemptions. -/

def within (p : Person) (ziva menstrual : Prop) := p=Person.eliezer ∧ (ziva ∨ menstrual) ∧ ¬menstrual

theorem scope (z m : Prop) : within Person.eliezer z m ↔ z ∧ ¬m := by
  unfold within at *
  grind

theorem broader (z m : Prop) (h : within Person.eliezer z m) : ¬within Person.eliezer z (m ∨ z) := by
  unfold within at *
  grind

end Talmud.LimitedAnalogy
