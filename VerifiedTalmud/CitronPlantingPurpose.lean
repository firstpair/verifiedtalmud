import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Orlah 1:1:11. Rav Huna treats a citron planted for the commandment as subject to orlah.
MODEL: Model the fruit-directed purpose, ordinary or ritual, without a timber aim. Compare a test restricted to ordinary fruit uses. The mixed timber case falls outside this route.
-/
namespace Talmud.CitronPlantingPurpose
open Catalog

def test (v : Person) (o r t : Prop) := v=«rav-huna» ∧ ((o ∨ r) ∧ ¬t)

theorem criterion (o r t : Prop) :
    test «rav-huna» o r t ∧ ¬test «rav-huna» o False t ↔ ¬o ∧ r ∧ ¬t := by
  simp [test] at * <;> grind

theorem boundary (o r t : Prop) (p : test «rav-huna» o r t) :
    (test «rav-huna» r o t ∧ ¬test «rav-huna» o r True) ∧ (¬o → r) := by
  simp [test] at * <;> grind

end Talmud.CitronPlantingPurpose
