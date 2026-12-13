import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 3b:9. The Rabbis question Rabbi Meir’s inference from two witnesses to liability for an offering by introducing a claim of intent.
MODEL: Hold proof of the deed fixed. Compare a prediction based solely on testimony t with an offering rule requiring absence of intentional action i. Model actual intent as an independent possible fact.
-/
namespace Talmud.WitnessIntentObjection
open Catalog

def test (v : Person) (t i : Prop) := v=«rabbi-meir» ∧ ((t ↔ ¬i))

theorem criterion (t : Prop) :
    ¬(test «rabbi-meir» t True ∧ test «rabbi-meir» t False) := by
  simp [test] at * <;> grind

theorem boundary (t i : Prop) (q : test «rabbi-meir» t i) :
    test «rabbi-meir» (¬t) (¬i) ∧ (t → ¬i) := by
  simp [test] at * <;> grind

end Talmud.WitnessIntentObjection
