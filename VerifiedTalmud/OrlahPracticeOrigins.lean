import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Orlah 3:7:6. Shmuel refers to local custom while Rabbi Yohanan argues the qualification was present in the Sinaitic transmission itself.
MODEL: Test two explanations for the qualified practice under the narrow assumption that it needs support in the relevant source. The practice alone does not establish provenance.
-/
namespace Talmud.OrlahPracticeOrigins
open Catalog

def test (v : Person) (c l t : Prop) := (v=«shmuel-(amora)» ∧ (c → l) ∨ v=«rabbi-yochanan-b-napacha» ∧ (c → t))

theorem criterion (c l t : Prop) :
    test «shmuel-(amora)» c l t ∧ ¬test «rabbi-yochanan-b-napacha» c l t ↔ c ∧ l ∧ ¬t := by
  simp [test,«shmuel-(amora)»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (c l t : Prop) (q : c) :
    (test «shmuel-(amora)» c l t ↔ test «rabbi-yochanan-b-napacha» c l t) ↔ (l ↔ t) := by
  simp [test,«shmuel-(amora)»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.OrlahPracticeOrigins
