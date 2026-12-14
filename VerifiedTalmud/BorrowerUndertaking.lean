import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 94a:9-10. Shmuel and Rabbi Yohanan consider a paid custodian assuming a borrower’s duties.
MODEL: Hold the express undertaking fixed. Contrast formal acquisition with reputational benefit as a further sufficient ground.
-/
namespace Talmud.BorrowerUndertaking
open Catalog

def test (v : Person) (k f : Prop) := (v=«shmuel-(amora)» ∧ k) ∨ (v=«rabbi-yochanan-b-napacha» ∧ (k ∨ f))

theorem criterion (k f : Prop) :
    test «rabbi-yochanan-b-napacha» k f ∧ ¬test «shmuel-(amora)» k f ↔ f ∧ ¬k := by
  simp [test,«shmuel-(amora)»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (k f : Prop) :
    (test «shmuel-(amora)» k f ↔ test «rabbi-yochanan-b-napacha» k f) ∧ (test «shmuel-(amora)» k (¬f) ↔ test «rabbi-yochanan-b-napacha» k (¬f)) ↔ k := by
  simp [test,«shmuel-(amora)»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.BorrowerUndertaking
