import VerifiedTalmud.Catalog

namespace Talmud.VowYears
open Catalog
set_option autoImplicit false

/-! Niddah 45b:2–10. Year n denotes the interval starting at
n years and a day. Hold other requirements of adulthood fixed.
Only the timing of inquiry into comprehension is modeled. -/
inductive View where | mishnah | reversed
def author : View → Person
  | .mishnah => «rabi»
  | .reversed => «rabbi-shimon-b-elazar»

def start : View → Bool → Nat
  | .mishnah,true | .reversed,false => 11
  | _,_ => 12

def binds (v : View) (girl : Bool) (y : Nat) (knows : Prop) :=
  start v girl < y ∨ y = start v girl ∧ knows

theorem inquiry_window (v : View) (g : Bool) (y : Nat) :
    (¬ (binds v g y True ↔ binds v g y False)) ↔ y = start v g := by
  unfold binds
  grind

theorem disputed_cases (v w : View)
    (h : author v = «rabi») (k : author w = «rabbi-shimon-b-elazar»)
    (g : Bool) (y : Nat) (knows : Prop) :
    (¬ (binds v g y knows ↔ binds w g y knows)) ↔
      (y = 11 ∧ knows) ∨ (y = 12 ∧ ¬ knows) := by
  cases v <;> cases w <;> cases g <;>
    simp [author,«rabi»,«rabbi-shimon-b-elazar»,binds,start] at * <;> grind

theorem both_thresholds (g : Bool) (y : Nat) (knows : Prop) :
    (∀ v, binds v g y knows) ↔ 12 < y ∨ y = 12 ∧ knows := by
  constructor
  · intro h
    have a := h .mishnah
    have b := h .reversed
    cases g <;> simp [binds,start] at * <;> grind
  · intro h v
    cases g <;> cases v <;> simp [binds,start] <;> grind

theorem exchange (v w : View) (h : author v = «rabi»)
    (k : author w = «rabbi-shimon-b-elazar») (g : Bool) (y : Nat) (knows : Prop) :
    binds v g y knows ↔ binds w (!g) y knows := by
  cases v <;> cases w <;> cases g <;> simp [author,«rabi»,«rabbi-shimon-b-elazar»,binds,start] at *

theorem early_failure (v : View) (h : author v = «rabi») (days : Nat) (later : 30 < days) :
    ∃ understands : Nat → Prop, (∀ i < 30, ¬ understands i) ∧
      binds v true 11 (understands (days-1)) := by
  cases v <;> simp [author,«rabi»,«rabbi-shimon-b-elazar»,binds,start] at *
  exact ⟨fun n => 30 ≤ n,by simp,by omega⟩

end Talmud.VowYears
