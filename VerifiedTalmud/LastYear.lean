import VerifiedTalmud.Catalog

namespace Talmud.LastYear
open Catalog
set_option autoImplicit false

/-! Niddah 47b:16–21. Keep the target year separate from
the amount of the last year counted. A day count runs from
the beginning of the last year. Do not assume a fixed year length. -/

inductive Method where | full | byWording
def reader : Method → Person
  | .full => «rav»
  | .byWording => «ulla»

/-- Apply the thirty-day teaching to the unmarked case under
Ulla's reading. This period is taken from the baraita in §18. -/
def qualifies (m : Method) (explicitDay : Prop) (length days : Nat) :=
  length ≤ days ∨ (m = .byWording ∧ ¬ explicitDay ∧ 30 ≤ days)

theorem disputed (m n : Method) (h : reader m = «rav») (k : reader n = «ulla»)
    (mark : Prop) (l d : Nat) :
    (¬ (qualifies m mark l d ↔ qualifies n mark l d)) ↔
    ¬ mark ∧ 30 ≤ d ∧ d < l := by
  cases m <;> cases n <;> simp [reader,«rav»,«ulla»,qualifies] at * <;> grind

theorem text_matters (m : Method) (l d : Nat) :
    (qualifies m False l d ∧ ¬ qualifies m True l d) ↔
      reader m = «ulla» ∧ 30 ≤ d ∧ d < l := by
  cases m <;> simp [qualifies,reader,«rav»,«ulla»] <;> grind

inductive Report where | lod | baraita

def transmitter : Report → Person
  | .lod => «rabi»
  | .baraita => «rabbi-yose-b-kippar»

def target : Report → Nat
  | .lod => 18
  | .baraita => 20

def reached (r : Report) (year days : Nat) :=
  target r < year ∨ target r = year ∧ 30 ≤ days

theorem different_targets (r s : Report) (a : transmitter r = «rabi»)
    (b : transmitter s = «rabbi-yose-b-kippar») (y d : Nat) :
    (reached r y d ∧ ¬ reached s y d) ↔
      (y = 18 ∧ 30 ≤ d) ∨ y = 19 ∨ (y = 20 ∧ d < 30) := by
  cases r <;> cases s <;>
    simp [transmitter,«rabi»,«rabbi-yose-b-kippar»,reached,target] at * <;> omega

theorem same_rule (r s : Report) (d : Nat) :
    reached r (target r) d ↔ reached s (target s) d := by
  simp [reached]

theorem identifies_method (m : Method) (r : Report) (length : Nat) (long : 30 < length) :
    (∀ d, qualifies m False length d ↔ reached r (target r) d) ↔ reader m = «ulla» := by
  constructor
  · intro h
    have k := h 30
    cases m <;> simp [reader,qualifies,reached] at * <;> omega
  · intro h d
    cases m <;> simp [reader,«rav»,«ulla»,qualifies,reached] at * <;> omega

end Talmud.LastYear
