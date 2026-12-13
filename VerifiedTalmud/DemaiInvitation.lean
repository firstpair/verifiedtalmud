import VerifiedTalmud.Catalog

namespace Talmud.DemaiInvitation
open Catalog
set_option autoImplicit false

/-! SOURCE majority bringing produce home. MODEL bound the
overlap with any hypothetical group of the same population.
Neither group is identified with those who tithed. -/
def report (p : Person) (home total : Nat) :=
  p = «rebbi-simeon-the-brother-of-rebbi-berekhiah» ∧ home ≤ total ∧ total < 2*home

theorem exceptions (h n : Nat) :
    report «rebbi-simeon-the-brother-of-rebbi-berekhiah» h n ↔
      h ≤ n ∧ n-h < h := by
  simp [report]
  omega

theorem any_minority (m : Nat) :
    ∃ h n, report «rebbi-simeon-the-brother-of-rebbi-berekhiah» h n ∧ n-h = m := by
  exact ⟨m+1,2*m+1,by simp [report]; omega⟩

theorem uncertain_tithe (h n : Nat)
    (k : report «rebbi-simeon-the-brother-of-rebbi-berekhiah» h n) :
    ∃ t u, t < u ∧ u ≤ h ∧ 2*t < n ∧ n < 2*u := by
  unfold report at k
  exact ⟨0,h,by omega⟩

/-! Given a separate count t of tithers, let x count those
among the h home-bringers. The complement has size n-h. -/
def feasible (h n t x : Nat) := x ≤ h ∧ x ≤ t ∧ t-x ≤ n-h

theorem sharp_minimum (h n t low : Nat) (k : t ≤ n)
    (m : report «rebbi-simeon-the-brother-of-rebbi-berekhiah» h n) :
    (∀ x, feasible h n t x → low ≤ x) ↔ low ≤ t-(n-h) := by
  unfold report at m
  constructor
  · intro a
    exact a (t-(n-h)) (by unfold feasible; omega)
  · intro a x j
    unfold feasible at j
    omega

theorem majority_overlap (h n t x : Nat)
    (m : report «rebbi-simeon-the-brother-of-rebbi-berekhiah» h n)
    (k : n < 2*t) (f : feasible h n t x) : 0 < x := by
  unfold report at m
  unfold feasible at f
  omega

end Talmud.DemaiInvitation
