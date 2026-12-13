import VerifiedTalmud.Catalog

/-!
SOURCE: Moed Katan 26a:9. The discussion answers the objection from Shmuel’s non-rending by limiting the bad-news rule to a majority.
MODEL: Assume the report concerns twelve thousand distinct members and that the sole disputed prerequisite here is strict majority. Infer a conditional bound, not a census.
-/
namespace Talmud.SamuelMajorityThreshold
open Catalog

def test (v : Person) (n t : Nat) := v=«shmuel-(amora)» ∧ (n≤t ∧ t<2*n)

theorem criterion (t : Nat) (h : 12000≤t) :
    ¬test «shmuel-(amora)» 12000 t ↔ 24000≤t := by
  simp [test] at * <;> grind

theorem boundary (n t : Nat) (q : n<t) :
    ¬test «shmuel-(amora)» n t ∧ test «shmuel-(amora)» (n+1) t ↔ t=2*n ∨ t=2*n+1 := by
  simp [test] at * <;> grind

end Talmud.SamuelMajorityThreshold
