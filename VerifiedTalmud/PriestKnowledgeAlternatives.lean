import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 17a:7-9. Rav Nahman reports Rabbah bar Avuha’s subject-matter distinction where another answer distinguishes degrees.
MODEL: Model correct responses on the reported corpse and creeping-creature questions using expertise in the first subject alone versus success through the third degree. The alternative is left personally unassigned.
-/
namespace Talmud.PriestKnowledgeAlternatives
open Catalog

def test (v w : Person) (r c : Prop) (d : Nat) := v=«rav-nachman-b-yaakov» ∧ w=«rabbah-b-avuha» ∧ ((r ∧ c) ∨ (¬r ∧ d≤3))

theorem criterion (c : Prop) (d : Nat) :
    (test «rav-nachman-b-yaakov» «rabbah-b-avuha» True c d ↔ test «rav-nachman-b-yaakov» «rabbah-b-avuha» False c d) ↔ (c ↔ d≤3) := by
  simp [test,«rav-nachman-b-yaakov»,«rabbah-b-avuha»] at * <;> grind

theorem boundary (d : Nat) :
    (test «rav-nachman-b-yaakov» «rabbah-b-avuha» True True d ∧ ¬test «rav-nachman-b-yaakov» «rabbah-b-avuha» False True d) ∨ (test «rav-nachman-b-yaakov» «rabbah-b-avuha» False False d ∧ ¬test «rav-nachman-b-yaakov» «rabbah-b-avuha» True False d) := by
  simp [test,«rav-nachman-b-yaakov»,«rabbah-b-avuha»] at * <;> grind

end Talmud.PriestKnowledgeAlternatives
