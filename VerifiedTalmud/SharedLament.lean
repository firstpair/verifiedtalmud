import VerifiedTalmud.Catalog

namespace Talmud.SharedLament
open Catalog

/- SOURCE: Jerusalem Talmud Sotah 9:16:1.
MODELING: Pinhas ben Yair and Eliezer the Great share the post-destruction lament over seeking and inquiry. Pinhas also mentions exposition. Compare just these clauses. -/

def pinhas (p : Person) (destroyed : Prop) (seek : Prop) (ask : Prop) (explain : Prop) := p=«rabbi-pinchas-b-yair» ∧ (destroyed → ¬seek ∧ ¬ask ∧ ¬explain)

def eliezer (p : Person) (destroyed : Prop) (seek : Prop) (ask : Prop) := p=Person.eliezer ∧ (destroyed → ¬seek ∧ ¬ask)

theorem sharedConsequences (destroyed : Prop) (seek : Prop) (ask : Prop) (explain : Prop) : pinhas «rabbi-pinchas-b-yair» destroyed seek ask explain → eliezer Person.eliezer destroyed seek ask := by
  unfold pinhas eliezer at *
  grind

theorem extraLament (destroyed : Prop) (seek : Prop) (ask : Prop) (explain : Prop) : eliezer Person.eliezer destroyed seek ask ∧ ¬pinhas «rabbi-pinchas-b-yair» destroyed seek ask explain ↔ destroyed ∧ ¬seek ∧ ¬ask ∧ explain := by
  unfold pinhas eliezer at *
  grind

end Talmud.SharedLament
