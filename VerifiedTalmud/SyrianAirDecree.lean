import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 8b:3. Rabbi Yehuda HaNasi and Rabbi Yose son of Rabbi Yehuda on enclosed entry abroad are compared with Syria.
MODEL: Assume enclosed passage. Flags denote Syrian location and actual contact with local soil. Include only impurity from soil or air, assuming direct soil exposure remains effective.
-/
namespace Talmud.SyrianAirDecree
open Catalog

def test (v : Person) (s c : Prop) := (v=«rabi» ∧ (c ∨ ¬s)) ∨ (v=«rabbi-yose-b-yehudah» ∧ c)

theorem criterion (s c : Prop) :
    (test «rabi» s c ↔ test «rabbi-yose-b-yehudah» s c) ↔ s ∨ c := by
  simp [test,«rabi»,«rabbi-yose-b-yehudah»] at * <;> grind

theorem boundary (s c : Prop) (h : test «rabi» s c) (k : ¬test «rabbi-yose-b-yehudah» s c) :
    ¬test «rabi» True c ∧ test «rabbi-yose-b-yehudah» s True ∧ ¬s := by
  simp [test,«rabi»,«rabbi-yose-b-yehudah»] at * <;> grind

end Talmud.SyrianAirDecree
