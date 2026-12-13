import VerifiedTalmud.Catalog

namespace Talmud.AtonementWindow
open Catalog
set_option autoImplicit false

/-! Jerusalem Shevuot 1:6:4,7–9. These are independent
comparisons within the discussion, not a combined ruling. -/

/-- Two proposed explanations of the unresolved instance.
Only rebellion is attributed to Levi in the report. -/
inductive Reason where | rebellion | ignorance

def source : Reason → Option Person
  | .rebellion => some «levi-sokhia»
  | .ignorance => none

def exceptional (v : Reason) (rebel knows : Prop) :=
  match v with
  | .rebellion => rebel
  | .ignorance => ¬ knows

theorem unknown_act (v : Reason) (h : source v = some «levi-sokhia») (rebel : Prop) :
    (exceptional .ignorance rebel False ∧ ¬ exceptional v rebel False) ↔ ¬ rebel := by
  cases v <;> simp [source,exceptional] at *

theorem no_equivalence (rebel knows : Prop) :
    (¬ (exceptional .rebellion rebel knows ↔ exceptional .ignorance rebel knows)) ↔
       (rebel ↔ knows) := by
  simp [exceptional]
  grind

/-- A statement dispensing with repentance in ordinary cases
versus the competing text requiring it. Preserve Rebbi's three
express exceptions without extending either report to §4. -/
inductive Teaching where | rebbi | other
def named : Teaching → Option Person
  | .rebbi => some «rabi»
  | .other => none

def meets (v : Teaching) (special repents : Prop) :=
  repents ∨ v = .rebbi ∧ ¬ special

theorem disputed (v : Teaching) (h : named v = some «rabi») (special repents : Prop) :
    (meets v special repents ∧ ¬ meets .other special repents) ↔
      ¬ special ∧ ¬ repents := by
  cases v <;> simp [named,meets] at *
  grind

/-- The transmission names several participants, among them
Ashian. Its unqualified wording is tested only for ordinary cases. -/
theorem ordinary_evidence (v : Teaching) :
    (meets v False False ∧ ¬ (∀ s, meets v s False)) ↔ named v = some «rabi» := by
  cases v <;> simp [named,meets]
  exact ⟨True,trivial⟩

/-- §9. In the absence of a goat, compare some positive elapsed
time with the end of the day. No duration is assigned to a tick. -/
inductive TimeRule where | gradual | atEnd

def attributed : TimeRule → Option Person
  | .gradual => some «rav-zera»
  | .atEnd => none

def begun (v : TimeRule) (elapsed close : Nat) :=
  match v with
  | .gradual => 0 < elapsed
  | .atEnd => close ≤ elapsed

theorem during_day (v : TimeRule) (h : attributed v = some «rav-zera»)
    (t n : Nat) (positive : 0 < n) :
    (¬ (begun v t n ↔ begun .atEnd t n)) ↔ 0 < t ∧ t < n := by
  cases v <;> simp [attributed,begun] at *
  omega

theorem intermediate_observation (n : Nat) :
    (∃ t, begun .gradual t n ∧ ¬ begun .atEnd t n) ↔ 2 ≤ n := by
  unfold begun
  constructor
  · rintro ⟨t,k,h⟩
    omega
  · exact fun h => ⟨1,by omega,by omega⟩

theorem coarse_observations (n : Nat) (positive : 0 < n) :
    ¬ ∃ f : Prop → Prop → TimeRule, ∀ v, f (begun v 0 n) (begun v n n) = v := by
  rintro ⟨f,h⟩
  have a := h .gradual
  have b := h .atEnd
  simp [begun,positive,show n ≠ 0 by omega] at a b
  grind

end Talmud.AtonementWindow
