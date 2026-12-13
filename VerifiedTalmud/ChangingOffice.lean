import VerifiedTalmud.Catalog

namespace Talmud.ChangingOffice
open Catalog
set_option autoImplicit false

/-! Jerusalem Talmud Horayot 3:2:1–8,13. Distinguish status at
discovery, the count of affected acts, and the force of a doubt.
Do not derive a general law about how many offerings must be brought. -/

inductive Position where | ordinary | timed
  deriving DecidableEq

def authority : Position → Option Person
  | .ordinary => none
  | .timed => some «shimon-bar-yochai»

/-- A single act before appointment, with no subsequent removal. -/
def liable (v : Position) (appointed learned : Nat) :=
  v = .ordinary ∨ learned < appointed

theorem knowledge_boundary (v : Position) (h : authority v = some «shimon-bar-yochai»)
    (appointed learned : Nat) (distinct : appointed ≠ learned) :
    (liable .ordinary appointed learned ∧ ¬ liable v appointed learned) ↔
    appointed < learned := by
  cases v <;> simp [authority,liable] at *
  omega

theorem disclosure_order (v : Position) (h : authority v = some «shimon-bar-yochai»)
    (early late : Nat) :
    (∃ ap, ap ≠ late ∧ liable v ap early ∧ ¬ liable v ap late) ↔ early+1 < late := by
  cases v <;> simp [authority] at h
  unfold liable
  constructor
  · rintro ⟨ap,_,k,_⟩
    simp at k
    omega
  · intro h
    exact ⟨early+1,by omega,Or.inr (by omega),by simp; omega⟩

/-- 3:2:13 gives the two explanations' verdicts on a triple
(before appointment, in office, after removal). A subset below
represents which entries an observer sees, not a different case. -/
inductive Reason where | officeAtones | unequalStatus

def counted (v : Reason) (first middle last : Nat) :=
  match v with
  | .officeAtones => middle + last
  | .unequalStatus => first + middle

theorem totals_conceal (pre during post : Nat) :
    counted .officeAtones pre during post = counted .unequalStatus pre during post ↔
    pre = post := by
  simp [counted]
  omega

theorem single_place (a b c : Nat) (one : a+b+c = 1) :
    (counted .officeAtones a b c = counted .unequalStatus a b c) ↔ b = 1 := by
  rw [totals_conceal]
  omega

/-- 3:2:5–8. The partial-atonement principle is tested only where
the final discovery carries no independent offering. -/
inductive View where | whole | portion
  deriving DecidableEq

def sage : View → Person
  | .whole => «rabbi-yochanan-b-napacha»
  | .portion => «rabbi-shimon-b-lakish»

def remainder (v : View) (total reached : Nat) : Nat :=
  if v = .whole ∧ 0 < reached then 0 else total - reached

theorem partial_only (x y : View) (a : sage x = «rabbi-yochanan-b-napacha»)
    (b : sage y = «rabbi-shimon-b-lakish») (n m : Nat) :
    remainder x n m ≠ remainder y n m ↔ 0 < m ∧ m < n := by
  cases x <;> cases y <;> simp [sage,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»,remainder] at *
  omega

/-- On the qualified reading, earlier awareness of a doubt matters
for the second view only for people subject to a suspended offering. -/
def fixes (v : View) (canBring doubt : Bool) : Prop :=
  v = .portion ∧ canBring ∧ doubt

theorem doubt_can_separate (x y : View) (a : sage x = «rabbi-yochanan-b-napacha»)
    (b : sage y = «rabbi-shimon-b-lakish») (eligible doubt : Bool) :
    (¬ (fixes x eligible doubt ↔ fixes y eligible doubt)) ↔ eligible ∧ doubt := by
  cases x <;> cases y <;> simp [sage,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»,fixes] at *

theorem priest_not_decisive (x y : View) (a : sage x = «rabbi-yochanan-b-napacha»)
    (b : sage y = «rabbi-shimon-b-lakish») :
    (∀ d, fixes x false d ↔ fixes y false d) ∧
    ∃ d, ¬ (fixes x true d ↔ fixes y true d) := by
  simp only [doubt_can_separate x y a b]
  simp [fixes]

end Talmud.ChangingOffice
