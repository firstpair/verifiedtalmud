import VerifiedTalmud.Catalog

namespace Talmud.WitnessScope
open Catalog
set_option autoImplicit false

/-! Makkot 1:4:2. Distinguish an earlier item being part of
one invalid unit from a personal disqualification predating
the court's finding. No starting date of disqualification is
inferred from the dates of the events described by witnesses. -/
inductive Explanation where | personal | singleUnit

def proponent : Explanation → Person
  | .personal => «rav-zera»
  | .singleUnit => «rebbi-abba-b-rebbi-mamal»

/-- Only previously delivered testimony is compared. In the
personal model assume the earlier disqualification already applied.
The unit-only explanation leaves independent items untouched. -/
def lost (v : Explanation) (sameUnit : Prop) := sameUnit ∨ v = .personal

theorem discriminating_case (v w : Explanation)
    (h : proponent v = «rav-zera») (k : proponent w = «rebbi-abba-b-rebbi-mamal»)
    (joined : Prop) :
    (lost v joined ∧ ¬ lost w joined) ↔ ¬ joined := by
  cases v <;> cases w <;>
    simp [proponent,«rav-zera»,«rebbi-abba-b-rebbi-mamal»,lost] at *

theorem all_observations {ι : Type} (joined : ι → Prop) :
    (∀ x, lost .personal (joined x) ↔ lost .singleUnit (joined x)) ↔ ∀ x, joined x := by
  simp [lost]

theorem separating_record {ι : Type} (joined : ι → Prop) :
    (∀ v w, (∀ x, lost v (joined x) ↔ lost w (joined x)) → v = w) ↔
      ∃ x, ¬ joined x := by
  constructor
  · intro h
    by_cases k : ∀ x, joined x
    · have bad := h .personal .singleUnit ((all_observations joined).mpr k)
      contradiction
    · simpa using k
  · rintro ⟨x,hx⟩ v w h
    have k := h x
    cases v <;> cases w <;> simp [lost,hx] at *

/-- Earlier dates in the example, independent of whether the
testimony was delivered together. -/
def prior (finding date : Nat) := date < finding

theorem earlier_too_early (start stop finding : Nat) (range : start ≤ stop)
    (before : stop < finding) :
    ¬ ∃ policy : Nat → Prop, (∀ d, prior finding d → ¬ policy d) ∧
      (∀ d, start ≤ d → d ≤ stop → policy d) := by
  rintro ⟨p,h,k⟩
  exact h start (by unfold prior; omega) (k start (by omega) range)

theorem many_joint_items (v : Explanation)
    (h : proponent v = «rebbi-abba-b-rebbi-mamal») (joint : Nat → Prop) :
    ∀ d : Nat, 2 ≤ d → d ≤ 5 → prior 11 d ∧ (lost v (joint d) ↔ joint d) := by
  intro d a b
  cases v <;> simp [proponent,«rav-zera»,«rebbi-abba-b-rebbi-mamal»,lost,prior] at *
  omega

end Talmud.WitnessScope
