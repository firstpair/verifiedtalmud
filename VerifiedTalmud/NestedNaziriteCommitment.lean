import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Nazir 1:1:2. Rabbi Yishmael reads the doubled language as permitting a new nazirite obligation within a present one.
MODEL: Count outstanding distinct obligations before and after a valid additional vow. No discharge during the utterance is assumed. Commencement and overlap of observance are left open.
-/
namespace Talmud.NestedNaziriteCommitment
open Catalog

def test (v : Person) (a b c : Nat) := v=«rabbi-yishmael-b-elisha» ∧ (0<a ∧ b=a+1 ∧ c≤b)

theorem criterion (a b c : Nat) (h : test «rabbi-yishmael-b-elisha» a b c) :
    b-c≤1 ↔ a≤c := by
  simp [test] at * <;> grind

theorem boundary (a b c : Nat) (h : test «rabbi-yishmael-b-elisha» a b c) :
    a-c=b-c ↔ c=b := by
  simp [test] at * <;> grind

end Talmud.NestedNaziriteCommitment
