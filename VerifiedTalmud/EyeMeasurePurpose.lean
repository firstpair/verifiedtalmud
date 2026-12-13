import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 80a:7. Hillel son of Rabbi Shmuel bar Nahmani limits Rabbi Shimon ben Elazar’s distinction between therapeutic and ornamental amounts.
MODEL: Compare thresholds in units of the amount for one eye. Outside the two-eye ornamental practice use the Mishnah’s one-eye example.
-/
namespace Talmud.EyeMeasurePurpose
open Catalog

def test (v w : Person) (t o : Prop) (x : Nat) := v=«rabbi-shimon-b-elazar» ∧ w=«rabbi-hillel-b-rabbi-shmuel-b-nahmani» ∧ (1≤x ∧ (t ∧ o → 2≤x))

theorem criterion (t o : Prop) (x : Nat) :
    test «rabbi-shimon-b-elazar» «rabbi-hillel-b-rabbi-shmuel-b-nahmani» t False x ∧ ¬test «rabbi-shimon-b-elazar» «rabbi-hillel-b-rabbi-shmuel-b-nahmani» t o x ↔ t ∧ o ∧ x=1 := by
  simp [test,«rabbi-shimon-b-elazar»,«rabbi-hillel-b-rabbi-shmuel-b-nahmani»] at * <;> grind

theorem boundary (x y : Nat) :
    test «rabbi-shimon-b-elazar» «rabbi-hillel-b-rabbi-shmuel-b-nahmani» True True (x+y) ∧ ¬test «rabbi-shimon-b-elazar» «rabbi-hillel-b-rabbi-shmuel-b-nahmani» True True x ∧ ¬test «rabbi-shimon-b-elazar» «rabbi-hillel-b-rabbi-shmuel-b-nahmani» True True y ↔ x=1 ∧ y=1 := by
  simp [test,«rabbi-shimon-b-elazar»,«rabbi-hillel-b-rabbi-shmuel-b-nahmani»] at * <;> grind

end Talmud.EyeMeasurePurpose
