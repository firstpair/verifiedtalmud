import VerifiedTalmud.Catalog
/-! 65b:13. In an established zav with an observed discharge, external cause or uncertainty about its nature suffices under this clause. Rava on 66a distinguishes a certain occurrence of uncertain type from an uncertain occurrence. This tests the clause alone. -/
namespace Talmud.UncertainKindAndUncertainOccurrence
open Catalog

def words : List String := ["אונסו", "וספיקו:"]

abbrev included744 (confirmed seen forced uncertainKind : Bool) := confirmed && seen && (forced || uncertainKind)

theorem textualCase (f u : Bool) :
    ((words.drop 0).take 2 = ["אונסו", "וספיקו:"]) ∧
    (included744 true true f u = true ↔ f = true ∨ u = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases u <;> decide

theorem consequence (c s : Bool) :
    ((words.drop 0).take 2 = ["אונסו", "וספיקו:"]) ∧
    (included744 c s false true = true ↔ c = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases s <;> decide

end Talmud.UncertainKindAndUncertainOccurrence
