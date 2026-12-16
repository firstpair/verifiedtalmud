import VerifiedTalmud.CatalogAdditions

/-!
SOURCE: Shabbat 118b:9. The objection to Rabbi Yose’s count of five is answered by identifying Vardimas with his son Menahem.
MODEL: Check that the five sons have distinct catalog keys. Treat the two labels for Menahem as the sole possible overlap. Allow a varying count of other people to test the dependence of the inference.
-/
namespace Talmud.VardimasDoubleCount
open Catalog

def test (v w : Person) (a : Prop) (k n : Nat) := v=«rabbi-yose-b-chalafta» ∧ w=«rabbi-menahem-b-r-yose» ∧ ((a ∧ n=k+1) ∨ (¬a ∧ n=k+2))

theorem criterion (a : Prop) :
    ([«rabbi-yishmael-b-yose», «rabbi-elazar-b-yose», «rebbi-halaphta-b-rebbi-yose», «rabbi-avtilas-b-yose», «rabbi-menahem-b-r-yose»] : List Person).Nodup ∧
    (test «rabbi-yose-b-chalafta» «rabbi-menahem-b-r-yose» a 4 5 ↔ a ∧ ¬test «rabbi-yose-b-chalafta» «rabbi-menahem-b-r-yose» a 4 6) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-yose-b-chalafta»,«rabbi-menahem-b-r-yose»] at * <;> grind

theorem boundary (k n x : Nat) (q : test «rabbi-yose-b-chalafta» «rabbi-menahem-b-r-yose» True k n) (h : test «rabbi-yose-b-chalafta» «rabbi-menahem-b-r-yose» False k x) :
    x=n+1 ∧ x-k=2 := by
  simp [test,«rabbi-yose-b-chalafta»,«rabbi-menahem-b-r-yose»] at * <;> grind

end Talmud.VardimasDoubleCount
