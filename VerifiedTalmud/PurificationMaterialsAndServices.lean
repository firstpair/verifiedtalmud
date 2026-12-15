import VerifiedTalmud.Catalog
/-! 58b:10. Classify the two materials separately from the two acts for which payment was discussed. Within the four examples this distinction allows the two statements about payment to coexist. -/
namespace Talmud.PurificationMaterialsAndServices
open Catalog

def words : List String := ["דיקא", "נמי", "דקתני", "הכא", "במי", "חטאת", "ובאפר", "פרה", "וקתני", "התם", "להזות", "ולקדש", "שמע", "מינה"]

inductive Item where | water | ashes | sprinkling | sanctifying deriving DecidableEq
open Item
abbrev service (x : Item) := x = sprinkling ∨ x = sanctifying

theorem textualCase  :
    ((words.drop 3).take 5 = ["הכא", "במי", "חטאת", "ובאפר", "פרה"] ∧
     (words.drop 9).take 3 = ["התם", "להזות", "ולקדש"]) ∧
    (¬ service water ∧ ¬ service ashes ∧ service sprinkling ∧ service sanctifying) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (x : Item) :
    ((words.drop 0).take 3 = ["דיקא", "נמי", "דקתני"] ∧
     (words.drop 12).take 2 = ["שמע", "מינה"]) ∧
    (¬ service x ↔ x = water ∨ x = ashes) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.PurificationMaterialsAndServices
