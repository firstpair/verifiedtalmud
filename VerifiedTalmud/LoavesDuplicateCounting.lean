import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 78a:8-10. Rav Mari tests the proposed agreement of Rabbi Yose and Rabbi Eliezer by counting the two loaves separately.
MODEL: Start from five entries. Merging the loaves with the communal offering loses one independent entry. Allow hypothetical extra entries to expose the repair required.
-/
namespace Talmud.LoavesDuplicateCounting
open Catalog

def test (v w : Person) (m : Prop) (x n : Nat) := v=«rabbi-yose-b-chalafta» ∧ w=«rabbi-eliezer-b-hyrcanus» ∧ ((m ∧ n=4+x ∨ ¬m ∧ n=5+x))

theorem criterion (m : Prop) :
    test «rabbi-yose-b-chalafta» «rabbi-eliezer-b-hyrcanus» m 0 5 ↔ ¬m := by
  simp [test,«rabbi-yose-b-chalafta»,«rabbi-eliezer-b-hyrcanus»] at * <;> grind

theorem boundary (x : Nat) :
    test «rabbi-yose-b-chalafta» «rabbi-eliezer-b-hyrcanus» True x 5 ↔ x=1 := by
  simp [test,«rabbi-yose-b-chalafta»,«rabbi-eliezer-b-hyrcanus»] at * <;> grind

end Talmud.LoavesDuplicateCounting
