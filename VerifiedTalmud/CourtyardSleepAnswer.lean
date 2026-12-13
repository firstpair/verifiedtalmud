import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yoma 3:2:7. Rabbi Hiyya allows an exception to the seating ban for Davidic kings while Resh Lakish does not, and sleep may be explained by leaning.
MODEL: For a sleeping person let k denote royal status and l leaning. Model sitting and leaning as the two candidate postures. Test compatibility with the respective bans.
-/
namespace Talmud.CourtyardSleepAnswer
open Catalog

def test (v : Person) (k l : Prop) := (v=«rabbi-chiyya» ∧ (k ∨ l)) ∨ (v=«rabbi-shimon-b-lakish» ∧ l)

theorem criterion (k l : Prop) :
    test «rabbi-chiyya» k l ∧ ¬test «rabbi-shimon-b-lakish» k l ↔ k ∧ ¬l := by
  simp [test,«rabbi-chiyya»,«rabbi-shimon-b-lakish»] at * <;> grind

theorem boundary (k l : Prop) (q : test «rabbi-chiyya» k l) :
    (test «rabbi-chiyya» (¬k) l ↔ test «rabbi-shimon-b-lakish» k l) := by
  simp [test,«rabbi-chiyya»,«rabbi-shimon-b-lakish»] at * <;> grind

end Talmud.CourtyardSleepAnswer
