import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 34a:2-4. A replacement for a faltering prayer leader is distinguished from a person invited in ordinary circumstances.
MODEL: Count invitations from one. In the model an emergency calls for immediate acceptance whereas the ordinary progression reaches acceptance on the third request. Compare readiness by a given request.
-/
namespace Talmud.ReplacementLeaderEtiquette
open Catalog

def test (r : Prop) (n : Nat) := (r ∧ 1≤n) ∨ (¬r ∧ 3≤n)

theorem criterion (n : Nat) :
    test True n ∧ ¬test False n ↔ n=1 ∨ n=2 := by
  simp [test] at * <;> omega

theorem boundary (n k : Nat) (h : test True n) (q : ¬test False n) :
    (test False (n+k) ↔ 3-n≤k) ∧ 3-n≤2 := by
  simp [test] at * <;> omega

end Talmud.ReplacementLeaderEtiquette
