import VerifiedTalmud.Catalog
/-! 106a:5. Track lighting and arranging separately from actual assistance during the burning. Allow one person to occupy multiple roles. -/
namespace Talmud.AssistanceDuringTheBurning
open Catalog

def words : List String := ["תנו", "רבנן", "השורף", "מטמא", "בגדים", "ולא", "המצית", "את", "האור", "מטמא", "בגדים", "ולא", "המסדר", "את", "המערכה", "מטמא", "בגדים", "ואיזהו", "השורף", "המסייע", "בשעת", "שריפה"]

abbrev qualifies (_lit _arranged assisting : Bool) := assisting
abbrev involved (lit arranged assisting : Bool) := lit || arranged || assisting

theorem textualCase (l a s : Bool) :
    ((words.drop 5).take 12 = ["ולא", "המצית", "את", "האור", "מטמא", "בגדים", "ולא", "המסדר", "את", "המערכה", "מטמא", "בגדים"]) ∧
    (involved l a s ≠ qualifies l a s ↔ s = false ∧ (l = true ∨ a = true)) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases a <;> cases s <;> decide

theorem consequence (l a : Bool) :
    ((words.drop 17).take 5 = ["ואיזהו", "השורף", "המסייע", "בשעת", "שריפה"]) ∧
    (qualifies l a true = true ∧ qualifies l a false = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases a <;> decide

end Talmud.AssistanceDuringTheBurning
