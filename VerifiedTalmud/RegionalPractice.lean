import VerifiedTalmud.Catalog

namespace Talmud.RegionalPractice
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 10:5:5.
MODELING: Compare the two local usages in the passage before the Purim objection. Either local form is effective after the fact. Do not extend this to other forms. -/

def judah (p : Person) (judea : Prop) (akivaForm : Prop) := p=Person.akiva ∧ judea ∧ akivaForm

def galilee (p : Person) (judea : Prop) (akivaForm : Prop) := p=«rabbi-yohanan-b-nuri» ∧ ¬judea ∧ ¬akivaForm

def exchange (judea : Prop) (akivaForm : Prop) (fulfilled : Prop) := ((judea ∧ ¬akivaForm) ∨ (¬judea ∧ akivaForm)) → fulfilled

theorem nonlocalValidity (judea : Prop) (akivaForm : Prop) (fulfilled : Prop) : ¬judah Person.akiva judea akivaForm → ¬galilee «rabbi-yohanan-b-nuri» judea akivaForm → exchange judea akivaForm fulfilled → fulfilled := by
  unfold judah galilee exchange at *
  grind

theorem ruleFailure (judea : Prop) (akivaForm : Prop) (fulfilled : Prop) : ¬fulfilled → (¬exchange judea akivaForm fulfilled ↔ ¬(judea ↔ akivaForm)) := by
  unfold exchange at *
  grind

end Talmud.RegionalPractice
