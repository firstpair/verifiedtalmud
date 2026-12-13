import VerifiedTalmud.Catalog

namespace Talmud.MonetaryParity
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 3:3:3.
MODELING: Compare Eleazar’s explicit warned intentional case with the later argument also exempting error. Leave unwarned intent undecided in the comparison. -/

def explicitCase (p : Person) (intentional : Prop) (warned : Prop) (exempt : Prop) := p=«rabbi-elazar-b-pedat» ∧ (intentional ∧ warned → exempt)

def expanded (intentional : Prop) (warned : Prop) (exempt : Prop) := (intentional ∧ warned ∨ ¬intentional) → exempt

theorem newCase (intentional : Prop) (warned : Prop) (exempt : Prop) : explicitCase «rabbi-elazar-b-pedat» intentional warned exempt ∧ ¬expanded intentional warned exempt ↔ ¬intentional ∧ ¬exempt := by
  unfold explicitCase expanded at *
  grind

theorem warningFixed (intentional : Prop) (warned : Prop) (exempt : Prop) : warned → (expanded intentional warned exempt ↔ exempt) ∧ (expanded intentional warned exempt → explicitCase «rabbi-elazar-b-pedat» intentional warned exempt) := by
  unfold explicitCase expanded at *
  grind

end Talmud.MonetaryParity
