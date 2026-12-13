import VerifiedTalmud.Catalog

namespace Talmud.MegillahCopiesInAsia
open Catalog

/- SOURCE: Jerusalem Talmud Megillah 4:1:9.
MODELING: Contrast Meir's emergency account and the alternative two-copy account. Use distinct increasing indices for physical copies and identify the draft as the one written from memory. -/

def one (p : Person) (draft : Nat) (readNumber : Nat) := p=«rabbi-meir» ∧ draft=readNumber

def two (p : Person) (draft : Nat) (copyNumber : Nat) (readNumber : Nat) := p=«rabbi-meir» ∧ draft<copyNumber ∧ copyNumber=readNumber

theorem distinctExemplars (draft : Nat) (copyNumber : Nat) (readNumber : Nat) : two «rabbi-meir» draft copyNumber readNumber → ¬one «rabbi-meir» draft readNumber ∧ draft<readNumber := by
  unfold one two at *
  grind

theorem whatALaterReadingShows (draft : Nat) (copyNumber : Nat) (readNumber : Nat) : (one «rabbi-meir» draft readNumber ∨ two «rabbi-meir» draft copyNumber readNumber) → draft≠readNumber → copyNumber=readNumber ∧ two «rabbi-meir» draft copyNumber readNumber := by
  unfold one two at *
  grind

end Talmud.MegillahCopiesInAsia
