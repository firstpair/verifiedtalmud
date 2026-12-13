import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 9a:3-4. Rabbi Akiva extends parity of an accessory to the positive case by an a fortiori inference.
MODEL: Compare parity on the adverse side with the additional transfer premise for attaching oneself to a good deed. Do not infer the reverse implication.
-/
namespace Talmud.AccessoryRewardTransfer
open Catalog

def test (v : Person) (a n p : Prop) := v=«rabbi-akiva» ∧ (a → (n → p))

theorem criterion (n p : Prop) :
    test «rabbi-akiva» False n p ∧ ¬test «rabbi-akiva» True n p ↔ n ∧ ¬p := by
  simp [test] at * <;> grind

theorem boundary (a n : Prop) :
    test «rabbi-akiva» a n True ∧ test «rabbi-akiva» a n False ↔ ¬a ∨ ¬n := by
  simp [test] at * <;> grind

end Talmud.AccessoryRewardTransfer
