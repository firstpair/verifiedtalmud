import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 21a:12. Rav Huna excludes the listed materials throughout Hanukkah. Rav Ḥisda allows them on weekdays.
MODEL: Count eligible nights among a fixed eight and treat nights subject to Sabbath restrictions as a supplied count.
-/
namespace Talmud.FestivalWicks
open Catalog

def test (v : Person) (sabbaths : Nat) := if v=«rav-huna» then 0 else 8-sabbaths

theorem band (s : Nat) (h : 1≤s) (k : s≤2) :
    test «rav-huna» s=0 ∧ 6≤test «rav-chisda» s ∧ test «rav-chisda» s≤7 := by
  simp [test,«rav-huna»,«rav-chisda»] at * <;> omega

theorem recover (a b : Nat) (h : a≤8) (k : b≤8) :
    (test «rav-chisda» a=test «rav-chisda» b ∧ test «rav-huna» a=test «rav-huna» b) ↔ a=b := by
  simp [test,«rav-huna»,«rav-chisda»] at * <;> omega

end Talmud.FestivalWicks
