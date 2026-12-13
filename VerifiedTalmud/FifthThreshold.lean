import VerifiedTalmud.Catalog

namespace Talmud.FifthThreshold
open Catalog
set_option autoImplicit false

/-! Jerusalem Talmud Bava Metzia 4:5:1,3. All monetary amounts
use a common subdivision. Compare two reported lower limits.
The calculation of the surcharge itself is supplied, not stipulated. -/
inductive Basis where | principal | fifth
  deriving DecidableEq

def report : Basis → Person × Person
  | .principal => («rabbi-yochanan-b-napacha», «rabbi-simon»)
  | .fifth => («rabbi-yochanan-b-napacha», «rabbi-yannai»)

def meets (v : Basis) (perutah capital addition : Nat) :=
  perutah ≤ if v = .principal then capital else addition

theorem difference (v w : Basis)
    (h : report v = («rabbi-yochanan-b-napacha», «rabbi-simon»))
    (k : report w = («rabbi-yochanan-b-napacha», «rabbi-yannai»))
    (p c f : Nat) (bound : f ≤ c) :
    (¬ (meets v p c f ↔ meets w p c f)) ↔ f < p ∧ p ≤ c := by
  cases v <;> cases w <;> simp [report,«rabbi-simon»,«rabbi-yannai»,meets] at *
  omega

theorem first_possible (v : Basis)
    (h : report v = («rabbi-yochanan-b-napacha», «rabbi-yannai»))
    (p c : Nat) (positive : 0 < p) :
    (∃ f, f ≤ c ∧ meets .principal p c f ∧ ¬ meets v p c f) ↔ p ≤ c := by
  cases v <;> simp [report,«rabbi-simon»,«rabbi-yannai»] at h
  constructor
  · rintro ⟨_,_,a,_⟩
    simpa [meets] using a
  · intro k
    exact ⟨p-1,by omega,by simp [meets,k],by simp [meets]; omega⟩

/-- Specialization if "a fifth" is one fifth of the enhanced total,
in a scale admitting exact amounts. -/
theorem enhanced_total (v : Basis)
    (h : report v = («rabbi-yochanan-b-napacha», «rabbi-yannai»))
    (p c f : Nat) (exactRate : c + f = 5 * f) :
    (meets .principal p c f ∧ ¬ meets v p c f) ↔ p ≤ c ∧ c < 4 * p := by
  cases v <;> simp [report,«rabbi-simon»,«rabbi-yannai»,meets] at *
  omega

theorem same_paid_total (p c f : Nat) (bound : f ≤ c) :
    c + (if p ≤ c then f else 0) = c + (if p ≤ f then f else 0) ↔
      c < p ∨ p ≤ f ∨ f = 0 := by
  (repeat' split) <;> omega

/-- Test how the same observations can distinguish the reports.
No inference from absence in an enumeration unless it is exhaustive. -/
def consistent (listed complete required : Prop) : Prop :=
  (listed → required) ∧ (complete → required → listed)

theorem omission_argument (principalComplete fifthComplete : Prop) :
    (¬ consistent False principalComplete True ∧ ¬ consistent False fifthComplete True) ↔
      principalComplete ∧ fifthComplete := by
  simp [consistent]

/-- If the only evidence is whether one-or-the-other list is
complete, the omissions can rule out at most one of the two views. -/
theorem uncertain_lists :
    ¬ ∃ winner : Basis, ∀ a b : Prop, (a ∨ b) → ¬ (a ∧ b) →
      (consistent False a True ↔ winner = .principal) ∧
      (consistent False b True ↔ winner = .fifth) := by
  rintro ⟨w,h⟩
  have x := h True False (by simp) (by simp)
  have y := h False True (by simp) (by simp)
  simp [consistent] at x y
  grind

end Talmud.FifthThreshold
