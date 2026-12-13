import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 29b:12. Rabbi Yose excepts preservation of the wick from his exemptions, citing charcoal production.
MODEL: Compare the named ruling with the opening list for the three conservation purposes. Flags c and x indicate a conservation case and specifically the wick. For the earlier listed cases outside conservation neither reading assigns liability.
-/
namespace Talmud.LampConservationException
open Catalog

def test (v : Person) (c x r : Prop) := v=«rabbi-yose-b-chalafta» ∧ (c ∧ (r → x))

theorem criterion (c x : Prop) :
    test «rabbi-yose-b-chalafta» c x False ∧ ¬test «rabbi-yose-b-chalafta» c x True ↔ c ∧ ¬x := by
  simp [test] at * <;> grind

theorem boundary (c r : Prop) :
    (test «rabbi-yose-b-chalafta» c True r ↔ test «rabbi-yose-b-chalafta» c False r) ↔ ¬c ∨ ¬r := by
  simp [test] at * <;> grind

end Talmud.LampConservationException
