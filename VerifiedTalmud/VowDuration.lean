import VerifiedTalmud.Catalog

namespace Talmud.VowDuration
open Catalog
set_option autoImplicit false

/-! Jerusalem Talmud Nedarim 8:1:1–7. Separate duration,
the effect of an interruption, and the list of excluded dates. -/

/-- 8:1:1,4. Time measured from the previous nightfall in a
common unit. Assume a fixed day length for this comparison only. -/
inductive Expression where | today | oneDay

def stillBound (v : Expression) (length start time : Nat) :=
  start ≤ time ∧ time < match v with
    | .today => length
    | .oneDay => start + length

theorem extra_interval (length start time : Nat) (inDay : start < length) :
    (stillBound .oneDay length start time ∧ ¬ stillBound .today length start time) ↔
    length ≤ time ∧ time < length + start := by
  simp only [stillBound]
  omega

theorem same_duration (length start : Nat) (inDay : start < length) :
    (∀ time, stillBound .today length start time ↔ stillBound .oneDay length start time) ↔
    start = 0 := by
  simp only [stillBound]
  constructor
  · intro h
    have := h length
    omega
  · intro h
    simp [h]

/-- 8:1:6. Scope restricted to the two mentioned incidents and vows.
The conclusion records whether this day is lost, not other consequences. -/
inductive Incident where | taste | ateOlive
  deriving DecidableEq

def report : Incident → Person
  | .taste => «rebbi-abba-hasida»
  | .ateOlive => «rabbi-abba»

inductive Commitment where | unspecified | thisDay
  deriving DecidableEq

def lost (v : Commitment) (x : Incident) := v = .unspecified ∧ x = .ateOlive

theorem different_effects (x y : Incident)
    (a : report x = «rebbi-abba-hasida») (b : report y = «rabbi-abba») (v : Commitment) :
    (¬ (lost v x ↔ lost v y)) ↔ v = .unspecified := by
  cases x <;> cases y <;> simp [report,lost,«rebbi-abba-hasida»,«rabbi-abba»] at *

theorem no_loss_inconclusive (x : Incident) (who : report x = «rebbi-abba-hasida») :
    (∀ c, ¬ lost c x) ∧ (∃ y, y ≠ x ∧ ¬ lost .thisDay y ∧ lost .unspecified y) := by
  cases x <;> simp [report,«rebbi-abba-hasida»,«rabbi-abba»] at who
  exact ⟨by simp [lost], .ateOlive, by decide,by simp [lost],rfl,rfl⟩

/-- 8:1:7. Base exemptions may overlap the Scroll calendar.
Focus on what is still excluded under each reading. -/
structure Dates where
  base : Nat → Prop
  scroll : Nat → Prop
  special : Nat → Prop
  subset : ∀ t, special t → scroll t

inductive Policy where | allListed | noneListed | exceptions
  deriving DecidableEq

def advocate : Policy → Option Person
  | .exceptions => some «rabbi-abba»
  | _ => none

def excluded (v : Policy) (x : Dates) (t : Nat) : Prop :=
  x.base t ∨ match v with
  | .allListed => x.scroll t
  | .noneListed => False
  | .exceptions => x.special t

theorem repeal_observable (v : Policy) (h : advocate v = some «rabbi-abba») (x : Dates) :
    (∃ t, excluded .allListed x t ∧ ¬ excluded v x t) ↔
      ∃ t, x.scroll t ∧ ¬ x.base t ∧ ¬ x.special t := by
  cases v <;> simp [advocate] at h
  apply exists_congr
  intro t
  simp [excluded]
  grind

theorem festival_evidence (v : Policy) (h : advocate v = some «rabbi-abba») (x : Dates)
    (t : Nat) (holiday : x.special t) :
    excluded v x t ∧ excluded .allListed x t ∧
    (¬ excluded .noneListed x t ↔ ¬ x.base t) := by
  cases v <;> simp [advocate] at h
  simp [excluded,holiday,x.subset t holiday]

theorem full_test (v : Policy) (h : advocate v = some «rabbi-abba») (x : Dates)
    (a b : Nat) (ha : x.special a ∧ ¬ x.base a)
    (hb : x.scroll b ∧ ¬ x.special b ∧ ¬ x.base b) (candidate : Policy) :
    (excluded candidate x a ∧ ¬ excluded candidate x b) ↔ candidate = v := by
  cases v <;> simp [advocate] at h
  cases candidate <;> simp [excluded,ha.1,ha.2,hb.1,hb.2.1,hb.2.2]

end Talmud.VowDuration
