import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Metzia 3:3:2. Rabbi Abbahu reports a complaint distinction and a parallel report in Rabbi Yohanan’s name uses informed witnesses.
MODEL: Compare whether the two distinctions separate the same pair of cases. Do not assume complaint and witness knowledge equivalent.
-/
namespace Talmud.RivalCasePartitions
open Catalog

def test (v w : Person) (a b c d : Prop) := v=«rabbi-abahu» ∧ w=«rabbi-yochanan-b-napacha» ∧ (((a ↔ b) ↔ (c ↔ d)))

theorem criterion (a b c d : Prop) (h : test «rabbi-abahu» «rabbi-yochanan-b-napacha» a b c d) (q : a ↔ c) :
    b ↔ d := by
  simp [test,«rabbi-abahu»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (a b c d : Prop) (h : test «rabbi-abahu» «rabbi-yochanan-b-napacha» a b c d) :
    test «rabbi-abahu» «rabbi-yochanan-b-napacha» a b (¬c) (¬d) ∧ ¬test «rabbi-abahu» «rabbi-yochanan-b-napacha» a b c (¬d) := by
  simp [test,«rabbi-abahu»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.RivalCasePartitions
