import VerifiedTalmud.Catalog

namespace Talmud.SharedOrUnownedCourt
open Catalog

/- SOURCE: Jerusalem Talmud Bava Kamma 1:2:5.
MODELING: Use Yirmeya's hypothetical inference from the shortened text. Contrast the express interpretation excluding a third-party courtyard. Neither means neither litigant owns it. -/

def shorter (p : Person) (exclusive : Prop) (liable : Prop) := p=«rabbi-yirmeyah» ∧ (liable ↔ ¬exclusive)

def restricted (shared : Prop) (liable : Prop) := liable ↔ shared

def cases (exclusive : Prop) (shared : Prop) (neither : Prop) := (exclusive ∧ ¬shared ∧ ¬neither) ∨ (¬exclusive ∧ ¬shared ∧ neither) ∨ (¬exclusive ∧ shared ∧ ¬neither)

theorem thirdpartyCourt (exclusive : Prop) (shared : Prop) (neither : Prop) (liable : Prop) : cases exclusive shared neither → shorter «rabbi-yirmeyah» exclusive liable → (¬restricted shared liable ↔ neither) := by
  unfold shorter restricted cases at *
  grind

theorem commonClassification (exclusive : Prop) (shared : Prop) (neither : Prop) (liable : Prop) : cases exclusive shared neither → shorter «rabbi-yirmeyah» exclusive liable → restricted shared liable → ¬neither ∧ (exclusive ↔ ¬shared) := by
  unfold shorter restricted cases at *
  grind

end Talmud.SharedOrUnownedCourt
