import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 6:5:2. Rav Ḥisda contrasts wine before and during a meal for covering later wine.
MODEL: Treat question as temporal coverage by an earlier blessing only. Assume the qualifying premeal context and an exclusive meal start.
-/
namespace Talmud.WineBlessingPhases
open Catalog

def test (v : Person) (blessing start finish later : Nat) := v=«rav-chisda» ∧ blessing<start ∧ start<finish ∧ finish<later

theorem criterion (b s f l k : Nat) (h : test «rav-chisda» b s f l) :
    test «rav-chisda» (b+k) s f l ↔ k<s-b := by
  simp [test] at * <;> grind

theorem boundary (b s f l k : Nat) (h : test «rav-chisda» b s f l) :
    test «rav-chisda» b s (f+k) l ↔ k<l-f := by
  simp [test] at * <;> grind

end Talmud.WineBlessingPhases
