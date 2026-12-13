import VerifiedTalmud.Catalog

namespace Talmud.PatriarchVerseCorrections
open Catalog

/- SOURCE: Jerusalem Talmud Taanit 2:2:6.
MODELING: Follow the count reported for Phineas. Hold all uncontested verses fixed and vary inclusion of the ladder passage and the blessing invoking the fathers. -/

def counted (core : Nat) (total : Nat) (ladder : Prop) (blessing : Prop) := ((ladder ∧ blessing ∧ total=core+2) ∨ (¬ladder ∧ ¬blessing ∧ total=core) ∨ ((ladder ↔ ¬blessing) ∧ total=core+1))

def standard (p : Person) (core : Nat) := p=«rabbi-pinchas» ∧ core+1=18

theorem extremes (core : Nat) (total : Nat) (ladder : Prop) (blessing : Prop) : standard «rabbi-pinchas» core → counted core total ladder blessing → (total=19 ↔ ladder ∧ blessing) ∧ (total=17 ↔ ¬ladder ∧ ¬blessing) := by
  unfold counted standard at *
  grind

theorem ambiguousTotal (core : Nat) (total : Nat) (ladder : Prop) (blessing : Prop) : standard «rabbi-pinchas» core → counted core total ladder blessing → (total=18 ↔ (ladder ↔ ¬blessing)) := by
  unfold counted standard at *
  grind

end Talmud.PatriarchVerseCorrections
