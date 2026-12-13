import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Rosh Hashanah 1:1:15. Rabbi Meir places the animal-tithe boundary at Elul while Ben Azzai isolates Elul births.
MODEL: Compare only Elul with the immediately following Tishrei. Use the threshold of ten and ask whether either available group reaches a full ten. Do not resolve the separate Av example.
-/
namespace Talmud.ElulCohortSeparation
open Catalog

def test (v : Person) (e t : Nat) := (v=«rabbi-meir» ∧ 10≤e+t) ∨ (v=«shimon-b-azzai» ∧ (10≤e ∨ 10≤t))

theorem criterion (e t : Nat) :
    test «rabbi-meir» e t ∧ ¬test «shimon-b-azzai» e t ↔ e<10 ∧ t<10 ∧ 10-e≤t := by
  simp [test,«rabbi-meir»,«shimon-b-azzai»] at * <;> grind

theorem boundary (e t : Nat) (q : ¬test «shimon-b-azzai» e t) :
    e+t≤18 ∧ (e+t=18 ↔ e=9 ∧ t=9) := by
  simp [test,«rabbi-meir»,«shimon-b-azzai»] at * <;> grind

end Talmud.ElulCohortSeparation
