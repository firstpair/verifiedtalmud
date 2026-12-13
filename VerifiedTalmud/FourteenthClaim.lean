import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sukkah 4:5:3. Abba objects to Zeira's proposed reinterpretation of the offering of the Fourteenth. Ulla bar Ishmael transmits the rule concerning an eve offering.
MODEL: Index events relative to the start of the festival and keep the joy and pilgrimage requirements independent. No resolution of the later night readings.
-/
namespace Talmud.FourteenthClaim
open Catalog

def namedFourteenth (v : Person) (time start : Nat) :=
  v = «rabbi-abba» ∧ time < start

def festivalReading (v : Person) (time start : Nat) :=
  v = «rav-zera» ∧ start ≤ time

def rule (v : Person) (t s : Nat) (pilgrimage : Prop) :=
  v = «ulla-bar-yishmael» ∧ (t < s → ¬ pilgrimage)

theorem collision (t s : Nat) :
    ¬ (namedFourteenth «rabbi-abba» t s ∧ festivalReading «rav-zera» t s) := by
  simp [namedFourteenth,festivalReading]

def pairAllowed (v : Person) (t s : Nat) (outcomes : Prop × Prop) :=
  rule v t s outcomes.1

theorem independent (t s : Nat) (h : namedFourteenth «rabbi-abba» t s) :
    (∀ p j, pairAllowed «ulla-bar-yishmael» t s (p,j) → ¬ p) ∧
    (∀ j, ∃ p, pairAllowed «ulla-bar-yishmael» t s (p,j)) := by
  constructor
  · exact fun _ _ k => k.2 h.2
  · exact fun _ => ⟨False,rfl, fun _ => id⟩

end Talmud.FourteenthClaim
