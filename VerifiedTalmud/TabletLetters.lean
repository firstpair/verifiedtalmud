import VerifiedTalmud.Catalog

namespace Talmud.TabletLetters
open Catalog

/- SOURCE: Yoma 37b:4–6.
MODELING: Use the initial-letter proposal reported by Reish Lakish about Helena’s tablet, whose name is supplied by the English context. Count one initial per word and other omitted letters. The objection leaves the historical format open. -/

def tabletLetters (p : Person) (words : Nat) (extra : Nat) (full : Nat) := p=«rabbi-shimon-b-lakish» ∧ (full=words+extra)

theorem criterion (words : Nat) (extra : Nat) (full : Nat) (h : tabletLetters «rabbi-shimon-b-lakish» words extra full) : words<full ↔ 0<extra := by
  unfold tabletLetters at *
  grind

theorem consequence (words : Nat) (extra : Nat) (full : Nat) (h : tabletLetters «rabbi-shimon-b-lakish» words extra full) (w e f : Nat) (k : tabletLetters «rabbi-shimon-b-lakish» w e f) : tabletLetters «rabbi-shimon-b-lakish» (words+w) (extra+e) (full+f) := by
  unfold tabletLetters at *
  grind

end Talmud.TabletLetters
