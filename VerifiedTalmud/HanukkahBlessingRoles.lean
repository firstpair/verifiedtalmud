import VerifiedTalmud.Catalog

/-!
SOURCE: Sukkah 46a:8. Rav Yehuda assigns three and two blessings to the lighter and viewer on day one, two and one later.
MODEL: Count first-day and later eligible occasions separately, without concurrent roles.
-/
namespace Talmud.HanukkahBlessingRoles
open Catalog

def test (v : Person) (first later total : Nat) (lights : Prop) := v=«rav-yehudah-b-yechezkel» ∧ (lights ∧ total=3*first+2*later ∨ ¬lights ∧ total=2*first+later)

theorem criterion (f l a b : Nat) (h : test «rav-yehudah-b-yechezkel» f l a True) (k : test «rav-yehudah-b-yechezkel» f l b False) :
    a-b=f+l ∧ 2*b-a=f := by
  simp [test] at * <;> grind

theorem boundary (f l a b : Nat) (h : test «rav-yehudah-b-yechezkel» f l a True) (k : test «rav-yehudah-b-yechezkel» f l b False) :
    2*a-3*b=l ∧ 3*b≤2*a := by
  simp [test] at * <;> grind

end Talmud.HanukkahBlessingRoles
