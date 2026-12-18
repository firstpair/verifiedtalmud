import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.DistractionDays

/-!
SOURCE: Zevachim 99a:16. Rabbi Yoḥanan’s third- and seventh-day requirement recurs with a variant transmitter name in Yoma 30b:8.
MODEL: Reuse the inclusive calendar model from Yoma. Compare possible timelines only, without combining actual obligations.
-/
namespace Talmud.DistractionOverlap
open Catalog

def test (v : Person) (s e l : Nat) := DistractionDays.test v s e l

def report : Person × Person := («yustai-ben-matun», «rabbi-yochanan-b-napacha»)

theorem collision (s e l t a b : Nat) (h : test «rabbi-yochanan-b-napacha» s e l) (k : test «rabbi-yochanan-b-napacha» t a b) :
    (report = («yustai-ben-matun», «rabbi-yochanan-b-napacha»)) ∧
    (l=a ↔ t=s+4) := by
  refine ⟨by decide, ?_⟩
  simp [test,DistractionDays.test] at * <;> omega

theorem separation (s e l t a b : Nat) (h : test «rabbi-yochanan-b-napacha» s e l) (k : test «rabbi-yochanan-b-napacha» t a b) :
    l<a ↔ s+5≤t := by
  simp [test,DistractionDays.test] at * <;> omega

end Talmud.DistractionOverlap
