import VerifiedTalmud.Catalog
/-! Yevamot 77a:1–2. SOURCE: Rabbi Abba reports Rav's
before-the-event test and the discussion accepts a checkable report
from Samuel's court. MODEL: distinguish timing and the availability
of the court. No inference that every later report is true. -/
namespace Talmud.TraditionTiming
open Catalog

def prior (via authority : Person) (t event : Nat) :=
  via=«rabbi-abba» ∧ authority=«rav» ∧ t<event

def review (witness judge : Person) (t event : Nat) (available : Bool) :=
  witness=«yeter-hayishmaelit» ∧ judge=«samuel-(prophet)» ∧ (prior «rabbi-abba» «rav» t event ∨ available=true)

theorem delay (t e : Nat) :
    prior «rabbi-abba» «rav» t (e+1) ∧ ¬ prior «rabbi-abba» «rav» t e ↔ t=e := by
  simp [prior]
  omega

theorem exceptionCase (t e : Nat) (v : Bool) :
    (review «yeter-hayishmaelit» «samuel-(prophet)» t e v ∧ ¬ prior «rabbi-abba» «rav» t e) ↔ e≤t ∧ v=true := by
  cases v <;> simp [review,prior]

theorem recover (t e : Nat) (h : e≤t) (v : Bool) :
    review «yeter-hayishmaelit» «samuel-(prophet)» t e v ↔ v=true := by
  simp [review,prior,Nat.not_lt.mpr h]

theorem available (t e : Nat) :
    review «yeter-hayishmaelit» «samuel-(prophet)» t e true ∧ (review «yeter-hayishmaelit» «samuel-(prophet)» t e false ↔ prior «rabbi-abba» «rav» t e) := by
  simp [review]

theorem invariant (t e d : Nat) (v : Bool) :
    review «yeter-hayishmaelit» «samuel-(prophet)» (t+d) (e+d) v ↔ review «yeter-hayishmaelit» «samuel-(prophet)» t e v := by
  simp [review,prior]

theorem earlier (s t e : Nat) (v : Bool) (st : s≤t)
    (h : review «yeter-hayishmaelit» «samuel-(prophet)» t e v) : review «yeter-hayishmaelit» «samuel-(prophet)» s e v := by
  simp [review,prior] at *
  grind

end Talmud.TraditionTiming
