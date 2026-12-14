import VerifiedTalmud.Catalog
/-! 78b:18–19. A true flag marks an explicit renunciation. Without an explicit renunciation the fill is not nullified. -/
namespace Talmud.StrawNullified
open Catalog

def paragraph18 : List String := ["מלא", "עפר:", "ואפילו", "בסתמא", "והתנן", "בית", "שמילאהו", "תבן", "או", "צרורות", "וביטלו", "בטל"]
def paragraph19 : List String := ["ביטלו", "אין"]

def words : List String := paragraph18 ++ paragraph19
abbrev nullified (declared : Bool) := declared

theorem textualCase (d : Bool) :
    ((words.drop 5).take 7 = ["בית", "שמילאהו", "תבן", "או", "צרורות", "וביטלו", "בטל"]) ∧
    (nullified d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    ((words.drop 12).take 2 = ["ביטלו", "אין"]) ∧
    (nullified false = false ∧ (nullified d = false ↔ d = false)) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.StrawNullified
