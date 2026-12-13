import VerifiedTalmud.Catalog

namespace Talmud.DillBeds
open Catalog

/- SOURCE: Jerusalem Talmud Peah 3:1:10.
MODELING: Use the three-site dill or mustard illustration with three occupied beds. Count required separations, not amounts. -/

def occupied (first : Nat) (second : Nat) (third : Nat) := first>0 ∧ second>0 ∧ third>0

def stalks (p : Person) (first : Nat) (second : Nat) (third : Nat) (due : Nat) := p=«shmuel-(amora)» ∧ due=first+second+third

def beds (p : Person) (due : Nat) := p=«rabbi-yochanan-b-napacha» ∧ due=3

theorem agreementLayout (first : Nat) (second : Nat) (third : Nat) (due : Nat) : occupied first second third → stalks «shmuel-(amora)» first second third due → (beds «rabbi-yochanan-b-napacha» due ↔ first=1 ∧ second=1 ∧ third=1) := by
  unfold occupied stalks beds at *
  grind

theorem excessCount (first : Nat) (second : Nat) (third : Nat) (due : Nat) : occupied first second third → stalks «shmuel-(amora)» first second third due → due-3=(first-1)+(second-1)+(third-1) := by
  unfold occupied stalks at *
  grind

end Talmud.DillBeds
