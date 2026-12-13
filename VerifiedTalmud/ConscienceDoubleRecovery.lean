import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 15:9:3. Rabbi Yohanan interprets payment to both as clearing the obligation before Heaven.
MODEL: Use the two-claimant confession and require either possible owner to receive a full amount regardless of identity. No court award inferred.
-/
namespace Talmud.ConscienceDoubleRecovery
open Catalog

def test (v : Person) (x a b : Nat) := v=«rabbi-yochanan-b-napacha» ∧ (x≤a ∧ x≤b)

theorem criterion (x a b : Nat) (h : test «rabbi-yochanan-b-napacha» x a b) :
    2*x≤a+b ∧ (a+b=2*x ↔ a=x ∧ b=x) := by
  simp [test] at * <;> grind

theorem boundary (x a b : Nat) (h : test «rabbi-yochanan-b-napacha» x a b) :
    a+b≤x → x=0 := by
  simp [test] at * <;> grind

end Talmud.ConscienceDoubleRecovery
