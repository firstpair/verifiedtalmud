import VerifiedTalmud.Catalog

namespace Talmud.VineyardReturn
open Catalog

/- SOURCE: Jerusalem Maaser Sheni 5:2:1–2. Fourth-year grapes.
MODELING: Compare the conditions after destruction, while redemption
near the wall is the baseline. A decision means actually exercising
the reserved power. A journey of one day is included. No real route
or distance is inferred. Only the transport obligation is tested. -/

def prior (trip day : Nat) := trip ≤ day
def discretionary (trip day : Nat) (decided : Prop) := prior trip day ∧ decided
def restoration (p : Person) (trip day : Nat) (rebuilt : Prop) :=
  p = «rabbi-yose-b-chalafta» ∧ prior trip day ∧ rebuilt

theorem difference (t d : Nat) (decision rebuilding : Prop) :
    (¬ (discretionary t d decision ↔ restoration «rabbi-yose-b-chalafta» t d rebuilding)) ↔
      t ≤ d ∧ ¬ (decision ↔ rebuilding) := by
  simp only [discretionary,restoration,prior]
  grind

theorem routeAgreement (d : Nat) (x y : Prop) :
    (∀ t, discretionary t d x ↔ restoration «rabbi-yose-b-chalafta» t d y) ↔
      (x ↔ y) := by
  constructor
  · intro h
    simpa [discretionary,prior,restoration] using h d
  · intro h t
    simp [discretionary,restoration,h]

theorem sampledRoutes (tested : Nat → Prop) (d : Nat) (x y : Prop) :
    (∀ t, tested t → (discretionary t d x ↔ restoration «rabbi-yose-b-chalafta» t d y)) ↔
      (x ↔ y) ∨ ∀ t, tested t → d < t := by
  constructor
  · intro law
    by_cases h : x ↔ y
    · exact .inl h
    · refine .inr (fun t ht => Nat.lt_of_not_ge (fun near => ?_))
      exact (difference t d x y).mpr ⟨near,h⟩ (law t ht)
  · rintro (e|far) t h
    · exact (routeAgreement d x y).mpr e t
    · have k : ¬ t ≤ d := Nat.not_le_of_gt (far t h)
      simp [restoration,discretionary,prior,k]

theorem marginalTrip (t d extra : Nat) (y : Prop) :
    (restoration «rabbi-yose-b-chalafta» t d y ∧
      ¬ restoration «rabbi-yose-b-chalafta» (t+extra) d y) ↔
      y ∧ t ≤ d ∧ d-t < extra := by
  unfold restoration prior
  grind

end Talmud.VineyardReturn
