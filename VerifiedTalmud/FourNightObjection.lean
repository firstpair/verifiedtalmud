import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 2:6:2. Rabbi Ḥaggai proposes a widow reading and the reply asks how it could accommodate four nights.
MODEL: Assume the incompatibility invoked by the reply. Test whether it defeats a general explanation without making any additional legal ruling.
-/
namespace Talmud.FourNightObjection
open Catalog

def test (v : Person) (w f q : Prop) := v=«rabbi-haggai» ∧ ((w → ¬f) ∧ (q → w))

theorem criterion (w f q : Prop) (h : test «rabbi-haggai» w f q) (k : f) :
    ¬w ∧ ¬q := by
  simp [test] at * <;> grind

theorem boundary (f : Prop) :
    (∃ w : Prop, test «rabbi-haggai» w f True) ↔ ¬f := by
  constructor
  · rintro ⟨w,k⟩
    simp [test] at k <;> grind
  · intro h
    exact ⟨True,by simp [test,h]⟩

end Talmud.FourNightObjection
