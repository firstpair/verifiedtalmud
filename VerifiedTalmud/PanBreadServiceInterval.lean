import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yoma 2:2:8. The apparent conflict over precedence is resolved by distinguishing fine flour from wine.
MODEL: Model the reported order flour f before pan bread p, with incense bowls i and wine w each later. Use integer time slots and do not impose a mutual order on the two later services.
-/
namespace Talmud.PanBreadServiceInterval
open Catalog

def test (f p i w : Nat) := f<p ∧ p<i ∧ p<w

theorem criterion (f p i w : Nat) (h : test f p i w) :
    f+2≤i ∧ f+2≤w ∧ test f p w i := by
  simp [test] at * <;> grind

theorem boundary (f i w : Nat) :
    (∃ p : Nat, test f p i w) ↔ f+2≤i ∧ f+2≤w := by
  constructor
  · rintro ⟨p,h⟩
    simp [test] at h <;> omega
  · intro h
    exact ⟨f+1, by simp [test] <;> omega⟩

end Talmud.PanBreadServiceInterval
