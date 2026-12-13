import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 2:1:12. Rav Aḥa reports Ḥisda’s inference permitting a prior start with continuation into Sabbath.
MODEL: Test just the distinction between initiation and continuation on discrete times, without extending to the disputed festival oil.
-/
namespace Talmud.SanctaContinuation
open Catalog

def test (v : Person) (start duration onset : Nat) := v=«rav-chisda» ∧ start<onset ∧ onset<start+duration

theorem criterion (s d : Nat) :
    (∃ t, test «rav-chisda» s d t) ↔ 2≤d := by
  constructor
  · rintro ⟨t,_,h,k⟩
    omega
  · intro h
    exact ⟨s+1,rfl,by omega⟩

theorem boundary (s d t k : Nat) (_h : test «rav-chisda» s d t) :
    test «rav-chisda» (s+k) d t ↔ s+k<t := by
  simp [test] at * <;> grind

end Talmud.SanctaContinuation
