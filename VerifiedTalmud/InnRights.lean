import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Eruvin 6:4:5. Justus ben Simon reports Boethos' distinction
in answer to Yohanan's comparison of homes and inns.
MODEL: compare obstacles to leasing. Lack of an obstacle is not a
positive ruling on other conditions.
-/
namespace Talmud.InnRights
open Catalog

def distinction (reporter source : Person) (share evict home : Prop) :=
  reporter = «rebbi-justus-b-rebbi-simon» ∧ source = «rebbi-boethos» ∧
    share ∧ (evict ↔ ¬home)

def obstacle (teacher : Person) (evict : Prop) :=
  teacher = «rabbi-shimon-b-lakish» ∧ evict

theorem sharedOccupancy (e s h : Prop)
    (witness : distinction «rebbi-justus-b-rebbi-simon» «rebbi-boethos» s e h) :
    (s ∧ ¬obstacle «rabbi-shimon-b-lakish» e) ↔ h := by
  simp [obstacle,witness.2.2.1,witness.2.2.2]

theorem sharingCannotDecide :
    ¬∃ f : Prop → Prop, ∀ e s h,
      distinction «rebbi-justus-b-rebbi-simon» «rebbi-boethos» s e h →
        (f s ↔ obstacle «rabbi-shimon-b-lakish» e) := by
  rintro ⟨f,r⟩
  have house := r False True True (by simp [distinction])
  have inn := r True True False (by simp [distinction])
  simp [obstacle] at house inn
  exact house inn

theorem missingPremise (h : Prop) :
    (∃ s e, distinction «rebbi-justus-b-rebbi-simon» «rebbi-boethos» s e h ∧
      s ∧ ¬obstacle «rabbi-shimon-b-lakish» e) ↔ h := by
  constructor
  · rintro ⟨s,e,d,x⟩
    exact (sharedOccupancy _ _ _ d).mp x
  · intro home
    exact ⟨True,False,by simp [distinction,obstacle,home]⟩

end Talmud.InnRights
