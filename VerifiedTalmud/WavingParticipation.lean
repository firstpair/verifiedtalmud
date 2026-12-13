import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 61b:6. Rav Yehuda distinguishes the offering’s need for waving from the owner’s participation.
MODEL: Aggregate one offering per owner from the two groups in the passage, tracking only owner participation.
-/
namespace Talmud.WavingParticipation
open Catalog

def test (v : Person) (men women waves owners : Nat) := v=«rav-yehudah-b-yechezkel» ∧ waves=men+women ∧ owners=men

theorem difference (m w a o : Nat) (h : test «rav-yehudah-b-yechezkel» m w a o) :
    a-o=w ∧ (a=o ↔ w=0) := by
  simp [test] at * <;> omega

theorem recover (m w a o x y : Nat) (h : test «rav-yehudah-b-yechezkel» m w a o) (k : test «rav-yehudah-b-yechezkel» x y a o) :
    m=x ∧ w=y := by
  simp [test] at * <;> omega

end Talmud.WavingParticipation
