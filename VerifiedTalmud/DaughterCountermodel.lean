import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 2:3:2. Rabbi Zeira recounts Rabbi Ḥiyya’s example of two maternal sisters with different fathers addressing the apparent missing daughter case.
MODEL: Hold the two qualifying brothers and the other conditions fixed. Test only which sister is the man’s daughter using father identifiers.
-/
namespace Talmud.DaughterCountermodel
open Catalog

def test (v : Person) (teacher : Person) (man first second : Nat) := v=«rav-zera» ∧ teacher=«rabbi-chiyya» ∧ man=first ∧ man≠second

theorem construct (a b : Nat) :
    (∃ m, test «rav-zera» «rabbi-chiyya» m a b) ↔ a≠b := by
  constructor
  · rintro ⟨m,h⟩; simp [test] at h; omega
  · intro h; exact ⟨a,by simp [test,h]⟩

theorem unique (m n a b : Nat) (h : test «rav-zera» «rabbi-chiyya» m a b) :
    (test «rav-zera» «rabbi-chiyya» n a b ↔ n=m) ∧ ¬test «rav-zera» «rabbi-chiyya» m b a := by
  simp [test,«rav-zera»,«rabbi-chiyya»] at * <;> omega

end Talmud.DaughterCountermodel
