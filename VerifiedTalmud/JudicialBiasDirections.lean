import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 7b:18. Rabbi Yehuda reads the warning against recognition as barring favoritism. The adjoining reading addresses hostility.
MODEL: Model departures above and below an impartial rating, testing first the favoritism constraint and then the two together. A numerical scale represents comparative treatment only.
-/
namespace Talmud.JudicialBiasDirections
open Catalog

def test (v : Person) (both : Prop) (fair actual : Nat) := v=«rabbi-yehudah-b-ilai» ∧ actual≤fair ∧ (both → fair≤actual)

theorem criterion (f a : Nat) :
    test «rabbi-yehudah-b-ilai» False f a ∧ ¬test «rabbi-yehudah-b-ilai» True f a ↔ a<f := by
  simp [test] at * <;> grind

theorem boundary (f a : Nat) :
    test «rabbi-yehudah-b-ilai» False f a ∧ test «rabbi-yehudah-b-ilai» False a f ↔ test «rabbi-yehudah-b-ilai» True f a := by
  simp [test] at * <;> grind

end Talmud.JudicialBiasDirections
