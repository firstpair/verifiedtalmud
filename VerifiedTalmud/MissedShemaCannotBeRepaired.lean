import VerifiedTalmud.Catalog
/-! 9b:9. The baraita lists the morning and evening Shema and the morning and evening prayer, one omission each. The first flag marks companions counted for a mitzva, the second that he was counted with them. -/
namespace Talmud.MissedShemaCannotBeRepaired
open Catalog

def words : List String := ["תניא", "נמי", "הכי", "מעוות", "לא", "יוכל", "לתקון", "זה", "שביטל", "ק\"ש", "של", "שחרית", "או", "קריאת", "שמע", "של", "ערבית", "או", "שביטל", "תפלה", "של", "שחרית", "או", "תפלה", "של", "ערבית", "וחסרון", "לא", "יוכל", "להימנות", "זה", "שנמנו", "חביריו", "לדבר", "מצוה", "והוא", "לא", "נמנה", "עמהן"]

abbrev lapses (shemaMorning shemaEvening prayerMorning prayerEvening : Nat) : Nat := shemaMorning + shemaEvening + prayerMorning + prayerEvening
abbrev wanting (companionsCounted heCounted : Bool) := companionsCounted && !heCounted

theorem textualCase (a b c d : Nat) :
    ((words.drop 7).take 10 = ["זה", "שביטל", "ק\"ש", "של", "שחרית", "או", "קריאת", "שמע", "של", "ערבית"]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → lapses a b c d = 4) := by
  refine ⟨by decide, ?_⟩
  unfold lapses
  omega

theorem consequence (c h : Bool) :
    ((words.drop 30).take 9 = ["זה", "שנמנו", "חביריו", "לדבר", "מצוה", "והוא", "לא", "נמנה", "עמהן"]) ∧
    (wanting true false = true ∧ wanting c true = false ∧ wanting false h = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases h <;> decide

end Talmud.MissedShemaCannotBeRepaired
