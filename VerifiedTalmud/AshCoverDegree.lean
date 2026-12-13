import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 3:1:8-9. The discussion allows incomplete ash covering and asks the scope of Rabbi Hiyya’s permission after renewed burning.
MODEL: Represent covering by portions of a positive total, and compare a retrospective reading with its disputed extension. The second flag is renewed burning and the third denotes completed use.
-/
namespace Talmud.AshCoverDegree
open Catalog

def test (v : Person) (e r b : Prop) (n x : Nat) := v=«rabbi-chiyya» ∧ (0<x ∧ x≤n ∧ (r → b ∨ e))

theorem criterion (r b : Prop) (n x : Nat) :
    test «rabbi-chiyya» True r b n x ∧ ¬test «rabbi-chiyya» False r b n x ↔ 0<x ∧ x≤n ∧ r ∧ ¬b := by
  simp [test] at * <;> grind

theorem boundary (e b : Prop) (n x : Nat) (h : 0<x) (q : x<n) :
    test «rabbi-chiyya» e True b n x ↔ test «rabbi-chiyya» e True b n n := by
  simp [test] at * <;> grind

end Talmud.AshCoverDegree
