import VerifiedTalmud.Catalog
/-! 53a:21–22. In the first alternative a caretaker needing light makes the lamp usable for the blessing. In the second alternative sufficient moonlight removes the practical need for the lamp. -/
namespace Talmud.CaretakerAndMoonlight
open Catalog

def paragraph21 : List String := ["ואי", "בעית", "אימא", "הא", "והא", "דאיכא", "אדם", "חשוב", "ולא", "קשיא", "הא", "דאיכא", "חזנא", "הא", "דליכא", "חזנא"]
def paragraph22 : List String := ["ואב\"א", "הא", "והא", "דאיכא", "חזנא", "ולא", "קשיא", "הא", "דאיכא", "סהרא", "והא", "דליכא", "סהרא:"]

def words : List String := paragraph21 ++ paragraph22
abbrev lamp171 (caretaker moon : Bool) := caretaker && !moon

theorem textualCase (c : Bool) :
    ((words.drop 3).take 5 = ["הא", "והא", "דאיכא", "אדם", "חשוב"] ∧
     (words.drop 10).take 6 = ["הא", "דאיכא", "חזנא", "הא", "דליכא", "חזנא"]) ∧
    (lamp171 c false = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (m : Bool) :
    ((words.drop 17).take 4 = ["הא", "והא", "דאיכא", "חזנא"] ∧
     (words.drop 23).take 6 = ["הא", "דאיכא", "סהרא", "והא", "דליכא", "סהרא:"]) ∧
    (lamp171 true m = !m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.CaretakerAndMoonlight
