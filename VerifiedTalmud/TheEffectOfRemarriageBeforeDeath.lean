import VerifiedTalmud.Catalog
/-! 108b:19. Fix the prior divorce and assume no other obstacle. Track this route to levirate marriage through remarriage and subsequent childless death. Rabbi Elazar objects in the continuation on 109a. Model only this route, which his objection excludes even after remarriage. -/
namespace Talmud.TheEffectOfRemarriageBeforeDeath
open Catalog

def words : List String := ["מתני׳", "המגרש", "את", "האשה", "והחזירה", "מותרת", "ליבם"]

abbrev initial327 (restored childless : Bool) := restored && childless
abbrev dissent327 (restored childless : Bool) := initial327 restored childless && !restored

theorem textualCase (r c : Bool) :
    ((words.drop 1).take 6 = ["המגרש", "את", "האשה", "והחזירה", "מותרת", "ליבם"]) ∧
    (initial327 r c = true ↔ r = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases c <;> decide

theorem consequence (c : Bool) :
    ((words.drop 4).take 3 = ["והחזירה", "מותרת", "ליבם"]) ∧
    (initial327 true c ≠ dissent327 true c ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.TheEffectOfRemarriageBeforeDeath
