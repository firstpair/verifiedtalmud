import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sheviit 4:8:4. Rabbi Jonah reports exclusion during Gog’s seven years, followed by Rabbi Yose’s repentance objection.
MODEL: Test the compatibility of exclusion with a sufficient restoration premise, without treating the objection as settled doctrine. Use offsets zero to six.
-/
namespace Talmud.GogIntervalObjection
open Catalog

def test (v : Person) (r j : Prop) (d : Nat) := v=«rabbi-yonah» ∧ ((d<7 → ¬j) ∧ (r → j))

theorem criterion (r : Prop) (d : Nat) :
    test «rabbi-yonah» r True d ∨ test «rabbi-yonah» r False d ↔ ¬r ∨ 7≤d := by
  simp [test] at * <;> grind

theorem boundary (r : Prop) (d : Nat) :
    test «rabbi-yonah» r True d ∧ test «rabbi-yonah» r False d ↔ ¬r ∧ 7≤d := by
  simp [test] at * <;> grind

end Talmud.GogIntervalObjection
