import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Batra 9:1:5. The scribe anticipates that a claim for the settlement will terminate maintenance and Rabbi Elazar denies having counseled the sons.
MODEL: Model the expected financial effect alone. Assume constant installment m over a horizon h with entitlement ending after c payments. The scribe remains anonymous and the story does not approve the conduct.
-/
namespace Talmud.WidowMaintenanceClaim
open Catalog

def test (h c m x : Nat) := x=min h c*m

theorem criterion (h c m x : Nat) (q : test h c m x) :
    (x<h*m ↔ c<h ∧ 0<m) := by
  simp [test] at q
  subst x
  constructor
  · intro a
    constructor
    · apply Classical.byContradiction
      intro z
      rw [Nat.min_eq_left (by omega : h≤c)] at a
      omega
    · cases m with
      | zero => simp at a
      | succ n => omega
  · rintro ⟨s,t⟩
    rw [Nat.min_eq_right (by omega : c≤h)]
    exact Nat.mul_lt_mul_of_pos_right s t

theorem boundary (h c m x : Nat) (q : test h c m x) :
    x+(h-c)*m=h*m := by
  simp [test] at q
  subst x
  rw [← Nat.add_mul,show min h c + (h-c)=h by omega]

end Talmud.WidowMaintenanceClaim
