import VerifiedTalmud.Catalog

namespace Talmud.StoreInterval
open Catalog

/- SOURCE: Jerusalem Talmud Avodah Zarah 5:6:1.
MODELING: Use the two alternative elapsed-time bounds only after an announced absence. Durations are arbitrary natural ticks. Do not assume either total is longer. This tests the textual time conditions without modeling physical processes. -/

def reached (p : Option Person) (a b elapsed : Nat) :=
  (p=none ∧ a≤elapsed) ∨ (p=some «rabban-shimon-b-gamliel-(ii)» ∧ b≤elapsed)

theorem both (a b t : Nat) :
    (reached none a b t ∧ reached (some «rabban-shimon-b-gamliel-(ii)») a b t) ↔
    max a b ≤ t := by
  simp [reached]
  omega

theorem implies (a b : Nat) :
    (∀ t, reached none a b t → reached (some «rabban-shimon-b-gamliel-(ii)») a b t) ↔ b≤a := by
  simp only [reached]
  constructor
  · intro h
    have z := h a
    simp at z
    exact z
  · intro h t z
    simp at z ⊢
    omega

theorem discrepancy (a b t : Nat) :
    ¬(reached none a b t ↔ reached (some «rabban-shimon-b-gamliel-(ii)») a b t) ↔
    min a b ≤ t ∧ t < max a b := by
  simp [reached]
  omega

end Talmud.StoreInterval
