import VerifiedTalmud.Catalog

/-!
SOURCE: Rosh Hashanah 25a:12-14. Akiva reassures Joshua that the appointed body’s determination stands through error, intent or misleading testimony.
MODEL: Compare the teaching to an alternative veto for any of those defects. Assume a competent court and actual determination.
-/
namespace Talmud.CalendarErrorAuthority
open Catalog

def test (v : Person) (hearer : Person) (veto mistaken deliberate misled : Prop) := v=«rabbi-akiva» ∧ hearer=«rabbi-yehoshua-b-hananyah» ∧ (veto → ¬mistaken ∧ ¬deliberate ∧ ¬misled)

theorem criterion (m d s : Prop) :
    test «rabbi-akiva» «rabbi-yehoshua-b-hananyah» False m d s ∧ ¬test «rabbi-akiva» «rabbi-yehoshua-b-hananyah» True m d s ↔ m ∨ d ∨ s := by
  simp [test,«rabbi-akiva»,«rabbi-yehoshua-b-hananyah»] at * <;> grind

theorem boundary (m d : Prop) :
    test «rabbi-akiva» «rabbi-yehoshua-b-hananyah» True m d False ∧ ¬test «rabbi-akiva» «rabbi-yehoshua-b-hananyah» True m d True ↔ ¬m ∧ ¬d := by
  simp [test,«rabbi-akiva»,«rabbi-yehoshua-b-hananyah»] at * <;> grind

end Talmud.CalendarErrorAuthority
