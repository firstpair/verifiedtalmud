import VerifiedTalmud.Catalog

/-!
SOURCE: Nazir 44b:3. The proposed proof tests the ninth-day offering against the eighth day predicted on acceptance.
MODEL: Formalize the provisional inference only, with a comparability condition for the reports. The bare Hillel is left unindexed and no final rejection is inferred.
-/
namespace Talmud.ShavingDayChallenge
open Catalog

def test (a c : Prop) (x : Nat) := (a ∧ c → x=8) ∧ x=9

theorem criterion (a c : Prop) (x : Nat) (q : test a c x) :
    (c → ¬a) ∧ (a → ¬c) := by
  simp [test] at * <;> grind

theorem boundary (c : Prop) (x : Nat) :
    test True c x ∧ test False c x ↔ ¬c ∧ x=9 := by
  simp [test] at * <;> grind

end Talmud.ShavingDayChallenge
