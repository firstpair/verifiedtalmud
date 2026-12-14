import VerifiedTalmud.Catalog

/-!
SOURCE: Meilah 12b:2-5. Rav’s vital-product distinction is tested by Rav Mesharshiyya’s objection about externally sourced material.
MODEL: Compare the initial necessity test with the response requiring bodily origin too. Only misuse is modeled, separate from prohibited benefit.
-/
namespace Talmud.ConsecratedProductsDistinction
open Catalog

def test (v : Person) (n o : Prop) := v=«rav» ∧ n ∨ v=«rav-mesharshiya» ∧ n ∧ o

theorem criterion (n o : Prop) :
    test «rav» n o ∧ ¬test «rav-mesharshiya» n o ↔ n ∧ ¬o := by
  simp [test,«rav»,«rav-mesharshiya»] at * <;> grind

theorem boundary (n o : Prop) (q : test «rav» n o) :
    (test «rav-mesharshiya» n o ↔ ¬test «rav-mesharshiya» n (¬o)) ∧ ¬test «rav-mesharshiya» (¬n) o := by
  simp [test,«rav»,«rav-mesharshiya»] at * <;> grind

end Talmud.ConsecratedProductsDistinction
