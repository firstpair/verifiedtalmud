import VerifiedTalmud.Catalog

namespace Talmud.PrayerSteps
open Catalog
set_option autoImplicit false

/-! Yoma 53b:2–5. Compare the order of actions, the pause
before return and the frame of reference for right and left.
Use ordinal ticks, not an elapsed-time prescription. -/
inductive Instruction where | departure | pause

def source : Instruction → Person × Option Person
  | .departure => («rabbi-alexandri»,some «rabbi-yehoshua-b-levi»)
  | .pause => («rav-mordekhai»,none)

/-- The three steps are finished at finish. A greeting may
coincide with the return in the coarse order model. -/
def satisfies (i : Instruction) (finish greeting back : Nat) :=
  finish < greeting ∧ greeting ≤ back ∧ (i = .pause → finish+1 < back)

theorem added_pause (v w : Instruction)
    (hv : source v = («rabbi-alexandri»,some «rabbi-yehoshua-b-levi»))
    (hw : source w = («rav-mordekhai»,none))
    (f g b : Nat) :
    (satisfies v f g b ∧ ¬ satisfies w f g b) ↔ g = f+1 ∧ b = g := by
  cases v <;> cases w <;> simp [source,satisfies] at *
  omega

theorem earliest_return (v : Instruction) (h : source v = («rav-mordekhai»,none))
    (f b : Nat) :
    (∃ g, satisfies v f g b) ↔ f+2 ≤ b := by
  cases v <;> simp [source] at h
  constructor
  · rintro ⟨g,_,_,k⟩
    have := k rfl
    omega
  · intro k
    exact ⟨f+1,by omega,by omega,by omega⟩

theorem separate_events (f g b : Nat) (h : g < b) :
    satisfies .departure f g b ↔ satisfies .pause f g b := by
  simp [satisfies]
  omega

inductive Frame where | own | facing
def observed : Frame → Person
  | .own => «abaye»
  | .facing => «rava»

/-- true denotes the worshipper's right. -/
def first : Frame → Bool
  | .own => true
  | .facing => false

theorem opposite (a b : Frame) (ha : observed a = «abaye») (hb : observed b = «rava») :
    ∀ side, side = first a ↔ side ≠ first b := by
  cases a <;> cases b <;> simp [observed,«abaye»,«rava»,first] at *

theorem shared_action_insufficient (continuous : Person → Prop)
    (a : continuous «abaye») (b : continuous «rava») :
    ¬ ∃ infer : Prop → Bool, ∀ v, infer (continuous (observed v)) = first v := by
  rintro ⟨f,h⟩
  have x := h .own
  have y := h .facing
  simp [observed,first,a,b] at x y
  grind

end Talmud.PrayerSteps
