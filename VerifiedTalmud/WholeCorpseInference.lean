import VerifiedTalmud.Catalog

/-!
SOURCE: Nazir 49b:6. Rabbi Yehuda questions listing the whole when an olive-sized part suffices.
MODEL: Test the size argument only. Use positive integer units for the olive and do not assume a whole always reaches the measure.
-/
namespace Talmud.WholeCorpseInference
open Catalog

def test (v : Person) (whole measure : Nat) := v=«rabbi-yehudah-b-ilai» ∧ ∃ part, measure≤part ∧ part≤whole

theorem criterion (w m : Nat) :
    test «rabbi-yehudah-b-ilai» w m ↔ m≤w := by
  constructor
  · rintro ⟨_,p,x,y⟩
    omega
  · intro h
    exact ⟨rfl,m,by omega⟩

theorem boundary (w m : Nat) (h : ¬test «rabbi-yehudah-b-ilai» w m) :
    w<m ∧ test «rabbi-yehudah-b-ilai» (w+(m-w)) m := by
  simp [criterion] at * <;> omega

end Talmud.WholeCorpseInference
