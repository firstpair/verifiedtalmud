import VerifiedTalmud.Catalog

namespace Talmud.LanguagesForUse
open Catalog

/- SOURCE: Jerusalem Talmud Megillah 1:9:3.
MODELING: Count satisfaction of the four pairings as a conjunction. The additional opinion appends the writing convention. No language is excluded from other uses by these recommendations. -/

def four (p : Person) (song : Prop) (battle : Prop) (dirge : Prop) (speech : Prop) := p=«rebbi-jonathan-from-bet-gubrin» ∧ song ∧ battle ∧ dirge ∧ speech

def extended (song : Prop) (battle : Prop) (dirge : Prop) (speech : Prop) (script : Prop) := song ∧ battle ∧ dirge ∧ speech ∧ script

theorem additionalPairing (song : Prop) (battle : Prop) (dirge : Prop) (speech : Prop) (script : Prop) : four «rebbi-jonathan-from-bet-gubrin» song battle dirge speech ∧ ¬extended song battle dirge speech script ↔ song ∧ battle ∧ dirge ∧ speech ∧ ¬script := by
  unfold four extended at *
  grind

theorem diagnosingOmissions (song : Prop) (battle : Prop) (dirge : Prop) (speech : Prop) (script : Prop) : speech → song → script → ¬four «rebbi-jonathan-from-bet-gubrin» song battle dirge speech → ¬battle ∨ ¬dirge := by
  unfold four at *
  grind

end Talmud.LanguagesForUse
