import VerifiedTalmud.Catalog

namespace Talmud.FlourDelay
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 2:7:1.
MODELING: Once flour was already added, distinguish permission to eat immediately from initial permission to add. Compare discrete event times assuming that eating is not earlier than mixing. No real-time grace interval is assigned. -/

def afterFact (p : Option Person) (mixed eaten : Nat) :=
  p=none ∧ mixed=eaten

theorem gap (m t : Nat) (h : m≤t) :
    (afterFact none m t ∧ ¬afterFact (some «rabbi-meir») m t) ↔ t-m=0 := by
  simp [afterFact]
  omega

theorem postpone (m t k : Nat) (h : m≤t) :
    afterFact none m (t+k) ↔ afterFact none m t ∧ k=0 := by
  simp [afterFact]
  omega

theorem allSchedules (m : Nat) (cap : Nat) :
    (∀ k, k≤cap → afterFact none m (m+k) ∧ ¬afterFact (some «rabbi-meir») m (m+k)) ↔ cap=0 := by
  constructor
  · intro h
    have z := h cap (Nat.le_refl _)
    simpa [afterFact] using z
  · intro h k e
    have b : k=0 := by omega
    simp [afterFact,b]

end Talmud.FlourDelay
