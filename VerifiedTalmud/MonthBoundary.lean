import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 71a:2. Rava distinguishes a calendar month from a fixed thirty-day period in Rabbi Yehuda’s statement.
MODEL: For the Israelite case use a full month of thirty days or a short month of twenty-nine. Model only the duration test.
-/
namespace Talmud.MonthBoundary
open Catalog

def test (v : Person) (month days : Nat) := v=«rava» ∧ days≤month

theorem split (m d : Nat) (h : m=29 ∨ m=30) :
    (d≤30 ∧ ¬test «rava» m d) ↔ m=29 ∧ d=30 := by
  simp [test] at * <;> omega

theorem unknown (d : Nat) :
    (∀ m, 29≤m → m≤30 → test «rava» m d) ↔ d≤29 := by
  constructor
  · intro h; exact (h 29 (by decide) (by decide)).2
  · intro k m h _; exact ⟨rfl,by omega⟩

end Talmud.MonthBoundary
