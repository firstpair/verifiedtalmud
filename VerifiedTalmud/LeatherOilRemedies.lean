import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sheviit 8:8:1. The Mishnah attributes one remedy for oiled leather to Rabbi Eliezer and another to the Sages, who require eating the equivalent value. Rabbi Akiva declines to elaborate.
MODEL: Test fulfillment of the stated remedies independently. Value consumed is credited up to the required amount. Do not infer Rabbi Akiva’s own view.
-/
namespace Talmud.LeatherOilRemedies
open Catalog

def test (v : Person) (sages disposed : Prop) (value eaten : Nat) := v=«rabbi-eliezer-b-hyrcanus» ∧ ((sages ∧ value≤eaten) ∨ (¬sages ∧ disposed))

theorem criterion (d : Prop) (v e : Nat) :
    test «rabbi-eliezer-b-hyrcanus» False d v e ∧ ¬test «rabbi-eliezer-b-hyrcanus» True d v e ↔ d ∧ 0<v-e := by
  simp [test] at * <;> grind

theorem boundary (d : Prop) (v e k : Nat) (h : test «rabbi-eliezer-b-hyrcanus» False d v e) :
    test «rabbi-eliezer-b-hyrcanus» True d v (e+k) ∧ test «rabbi-eliezer-b-hyrcanus» False d v (e+k) ↔ v-e≤k := by
  simp [test] at * <;> grind

end Talmud.LeatherOilRemedies
