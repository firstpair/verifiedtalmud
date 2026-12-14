import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sanhedrin 11:5:9. Rabbi Yohanan in Rabbi Shimon bar Yohai’s name resolves the collective clause despite the report of Ahab alone.
MODEL: Hold the individual outcome fixed. Model the collective obligation as discharged by a further collective outcome or by representative atonement. This is a reading of the narrative.
-/
namespace Talmud.AhabCollectiveAtonement
open Catalog

def test (v w : Person) (r c a : Prop) := v=«rabbi-yochanan-b-napacha» ∧ w=«shimon-bar-yochai» ∧ (r → c ∨ a)

theorem criterion (r c : Prop) :
    test «rabbi-yochanan-b-napacha» «shimon-bar-yochai» r c True ∧ ¬test «rabbi-yochanan-b-napacha» «shimon-bar-yochai» r c False ↔ r ∧ ¬c := by
  simp [test,«rabbi-yochanan-b-napacha»,«shimon-bar-yochai»] at * <;> grind

theorem boundary (r c a : Prop) (h : test «rabbi-yochanan-b-napacha» «shimon-bar-yochai» r c a) (q : r) :
    (¬test «rabbi-yochanan-b-napacha» «shimon-bar-yochai» r (¬c) a ↔ ¬a) ∧ (¬test «rabbi-yochanan-b-napacha» «shimon-bar-yochai» r c (¬a) ↔ ¬c) := by
  simp [test,«rabbi-yochanan-b-napacha»,«shimon-bar-yochai»] at * <;> grind

end Talmud.AhabCollectiveAtonement
