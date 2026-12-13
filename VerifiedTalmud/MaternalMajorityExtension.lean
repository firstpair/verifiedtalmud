import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 75a:17-18. The second statement of Shmuel adds credibility even against an adverse majority.
MODEL: Compare the proposed limited reading with both statements together and leave exact ties outside the cases.
-/
namespace Talmud.MaternalMajorityExtension
open Catalog

def test (v : Person) (e : Prop) (f u : Nat) := v=«shmuel-(amora)» ∧ (u<f ∨ (e ∧ f<u))

theorem criterion (f u : Nat) :
    test «shmuel-(amora)» True f u ∧ ¬test «shmuel-(amora)» False f u ↔ f<u := by
  simp [test] at * <;> grind

theorem boundary (f u k : Nat) (h : test «shmuel-(amora)» True f u) (q : ¬test «shmuel-(amora)» False f u) :
    test «shmuel-(amora)» False (f+k) u ↔ u-f+1≤k := by
  simp [test] at * <;> grind

end Talmud.MaternalMajorityExtension
