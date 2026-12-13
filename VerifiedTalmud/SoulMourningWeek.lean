import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 152a:15. Ḥisda speaks of mourning throughout seven days.
MODEL: Treat the starting day as day one and compare two proposed seven-day spans on discrete dates.
-/
namespace Talmud.SoulMourningWeek
open Catalog

def test (v : Person) (start day : Nat) := v=«rav-chisda» ∧ start≤day ∧ day<start+7

theorem criterion (a b : Nat) (_h : a≤b) :
    test «rav-chisda» a b ↔ test «rav-chisda» b (a+6) := by
  simp [test] at * <;> grind

theorem boundary (a d : Nat) :
    test «rav-chisda» a d ∧ test «rav-chisda» (a+6) d ↔ d=a+6 := by
  simp [test] at * <;> grind

end Talmud.SoulMourningWeek
