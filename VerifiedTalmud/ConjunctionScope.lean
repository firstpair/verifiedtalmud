import VerifiedTalmud.Catalog

namespace Talmud.ConjunctionScope
open Catalog

/- SOURCE: Sanhedrin 51b:14–19.
MODELING: Compare only the textual scope of the priest's daughter clause. Treat betrothal and completed marriage as distinct stages. Rabbi Akiva combines a marital bond from the verbal analogy with an inclusive conjunction. Rabbi Yishmael presses for the full young-betrothed restriction. -/

def narrow (p : Person) (betrothed : Prop) (young : Prop) := p=«rabbi-yishmael-b-elisha» ∧ young ∧ betrothed

def bond (p : Person) (betrothed : Prop) (married : Prop) := p=Person.akiva ∧ (betrothed ∨ married)

theorem exactExpansion (betrothed : Prop) (married : Prop) (young : Prop) : ¬(betrothed ∧ married) → (bond Person.akiva betrothed married ∧ ¬narrow «rabbi-yishmael-b-elisha» betrothed young ↔ married ∨ (betrothed ∧ ¬young)) := by
  unfold narrow bond at *
  grind

theorem limitOfTheObjection (young : Prop) : bond Person.akiva False True ∧ ¬bond Person.akiva False False ∧ ¬narrow «rabbi-yishmael-b-elisha» False young := by
  unfold narrow bond at *
  grind

end Talmud.ConjunctionScope
