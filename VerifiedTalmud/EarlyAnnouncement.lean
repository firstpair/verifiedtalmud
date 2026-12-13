import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 4:1:2. Rabbi Yoḥanan’s announcement concern is contrasted with the requirement of present eligibility for levirate marriage.
MODEL: Compare the independent grounds against immediate ḥalitza within the waiting period. No decision outside that setting.
-/
namespace Talmud.EarlyAnnouncement
open Catalog

def test (v : Person) (publicNotice : Prop) := v=«rabbi-yochanan-b-napacha» ∧ ¬publicNotice

theorem contrast (p e : Prop) :
    test «rabbi-yochanan-b-napacha» p ∧ ¬e ↔ ¬p ∧ ¬e := by
  simp [test] at * <;> grind

theorem reverse (p e : Prop) :
    (test «rabbi-yochanan-b-napacha» p ↔ e) ↔ (p ↔ ¬e) := by
  simp [test] at * <;> grind

end Talmud.EarlyAnnouncement
