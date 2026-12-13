import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 35b:4-5. Rav Pappa asks how Rabbah can explain the Mishnah and the answer requires the Rabbi Yohanan route.
MODEL: Model three alternative objections to the proposed attributions, not the underlying offenses. Let m, n and i mean the respective objections stand. Let y denote the independent Rabbi Yohanan explanation. Treat these four routes as exhaustive for the argument.
-/
namespace Talmud.FineAttributionAlternatives
open Catalog

def test (v w : Person) (m n i y : Prop) := v=«rav-pappa» ∧ w=«rabbah-b-nachmani» ∧ (¬m ∨ ¬n ∨ ¬i ∨ y)

theorem criterion (m n i : Prop) :
    test «rav-pappa» «rabbah-b-nachmani» m n i True ∧ ¬test «rav-pappa» «rabbah-b-nachmani» m n i False ↔ m ∧ n ∧ i := by
  simp [test,«rav-pappa»,«rabbah-b-nachmani»] at * <;> grind

theorem boundary (m n : Prop) :
    test «rav-pappa» «rabbah-b-nachmani» m n False False ∧ ¬test «rav-pappa» «rabbah-b-nachmani» m n True False ↔ m ∧ n := by
  simp [test,«rav-pappa»,«rabbah-b-nachmani»] at * <;> grind

end Talmud.FineAttributionAlternatives
