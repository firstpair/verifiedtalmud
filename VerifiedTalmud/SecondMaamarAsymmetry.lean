import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 96b:3-4. Ben Azzai distinguishes duplication of parties on the two sides of a levirate betrothal.
MODEL: Restrict to the two arrangements with one extra participant. Count men and women by positive natural numbers and ask whether a second act takes effect.
-/
namespace Talmud.SecondMaamarAsymmetry
open Catalog

def test (v : Person) (m k : Nat) := v=«shimon-b-azzai» ∧ (0<m ∧ 0<k ∧ m+k=3 ∧ 1<m)

theorem criterion (m k : Nat) (h : test «shimon-b-azzai» m k) :
    m=2 ∧ k=1 ∧ ¬test «shimon-b-azzai» k m := by
  simp [test] at * <;> grind

theorem boundary (m k : Nat) (p : 0<m) (q : 0<k) (r : m+k=3) :
    ¬test «shimon-b-azzai» m k ↔ test «shimon-b-azzai» k m := by
  simp [test] at * <;> grind

end Talmud.SecondMaamarAsymmetry
