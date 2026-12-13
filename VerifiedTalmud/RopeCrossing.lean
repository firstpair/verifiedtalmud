import VerifiedTalmud.Catalog

namespace Talmud.RopeCrossing
open Catalog

/- SOURCE: Beitzah 7b:3.
MODELING: Separate the usual crossing rule from a claim of physical impossibility. Bridge denotes the ordinary bridge, excluding the narrow crossing in the recorded incident. -/

def ordinary (river : Prop) (bridge : Prop) := ¬river ∨ bridge

def incident (river : Prop) (bridge : Prop) (rope : Prop) (crossed : Prop) := river ∧ rope ∧ ¬bridge ∧ crossed

def possible (river : Prop) (bridge : Prop) (rope : Prop) := ¬river ∨ bridge ∨ rope

theorem counterexample (river : Prop) (bridge : Prop) (rope : Prop) (crossed : Prop) : incident river bridge rope crossed → ¬(crossed → ordinary river bridge) ∧ (crossed → possible river bridge rope) := by
  unfold ordinary incident possible at *
  grind

theorem revisedScope (river : Prop) (bridge : Prop) (rope : Prop) : possible river bridge rope ∧ ¬ordinary river bridge ↔ river ∧ ¬bridge ∧ rope := by
  unfold ordinary possible at *
  grind

end Talmud.RopeCrossing
