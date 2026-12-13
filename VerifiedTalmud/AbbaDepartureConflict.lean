import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 24b:8. Rabbi Abba wished to leave Babylonia for Israel despite Rav Yehuda’s restriction pending recall.
MODEL: Use the cited temporal reading to model the concern. Assume a recall date c, a contemplated departure t and a route from Babylonia to Israel b. Do not infer that every other departure is permissible.
-/
namespace Talmud.AbbaDepartureConflict
open Catalog

def test (v w : Person) (b : Prop) (c t : Nat) := v=«rabbi-abba» ∧ w=«rav-yehudah-b-yechezkel» ∧ (b ∧ t<c)

theorem criterion (b : Prop) (c t k : Nat) :
    test «rabbi-abba» «rav-yehudah-b-yechezkel» b c t ∧ ¬test «rabbi-abba» «rav-yehudah-b-yechezkel» b c (t+k) ↔ b ∧ t<c ∧ c-t≤k := by
  simp [test,«rabbi-abba»,«rav-yehudah-b-yechezkel»] at * <;> grind

theorem boundary (c t u : Nat) (h : test «rabbi-abba» «rav-yehudah-b-yechezkel» True c t) (k : ¬test «rabbi-abba» «rav-yehudah-b-yechezkel» True c u) :
    t<u ∧ c-t≤u-t := by
  simp [test,«rabbi-abba»,«rav-yehudah-b-yechezkel»] at * <;> omega

end Talmud.AbbaDepartureConflict
