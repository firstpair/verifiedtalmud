import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kilayim 3:4:1,6.
MODEL: One depth-qualified hole, four sides. Treat each side that
faces unused ground as available. Distinguish the reported four-seed
layout from a conjectured maximum. The two-per-side suggestion is a
question and is never taken as an independent permission.
-/

namespace Talmud.SeedCompass
open Catalog

structure Layout where
  north : Nat
  east : Nat
  south : Nat
  west : Nat

def total (a : Layout) := a.north + a.east + a.south + a.west

def fits (reporter source : Person) (cap : Nat) (a : Layout) : Prop :=
  reporter = «simeon-of-nerash» ∧ source = «rabbi-shimon-b-lakish» ∧
  a.north ≤ cap ∧ a.east ≤ cap ∧ a.south ≤ cap ∧ a.west ≤ cap

theorem bound (a : Layout) (k : Nat)
    (h : fits «simeon-of-nerash» «rabbi-shimon-b-lakish» k a) :
    total a ≤ 4*k := by
  unfold total
  unfold fits at h
  omega

theorem uniqueFull (a : Layout) (k : Nat)
    (h : fits «simeon-of-nerash» «rabbi-shimon-b-lakish» k a) :
    total a = 4*k ↔ a = ⟨k,k,k,k⟩ := by
  cases a
  simp [fits,total] at h ⊢
  omega

theorem manaChallenge :
    ∃ a, fits «simeon-of-nerash» «rabbi-shimon-b-lakish» 2 a ∧
      total a = 8 ∧ ¬ fits «simeon-of-nerash» «rabbi-shimon-b-lakish» 1 a := by
  exact ⟨⟨2,2,2,2⟩,by unfold fits; decide⟩

theorem overFour (k : Nat) :
    (∃ a, fits «simeon-of-nerash» «rabbi-shimon-b-lakish» k a ∧ total a > 4) ↔
    2 ≤ k := by
  constructor
  · rintro ⟨a,h,e⟩
    have := bound a k h
    omega
  · intro h
    exact ⟨⟨2,2,2,2⟩,by simp [fits,h],by decide⟩

theorem missingDirection (a : Layout) (k : Nat)
    (h : fits «simeon-of-nerash» «rabbi-shimon-b-lakish» k a)
    (empty : a.north = 0 ∨ a.east = 0 ∨ a.south = 0 ∨ a.west = 0) :
    total a ≤ 3*k := by
  unfold total
  unfold fits at h
  omega

end Talmud.SeedCompass
