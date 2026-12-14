import VerifiedTalmud.Catalog
/-! 75b:18–19. Restrict to a case with a relevant transfer of taste and no other issue. Both positions prohibit an unimpaired contribution. Strict also prohibits a detrimental one. Keep the interpretive position fixed while changing the effect of the flavor. -/
namespace Talmud.ImpairedFlavorReadings
open Catalog

def paragraph18 : List String := ["וכולן", "שנשתמש", "בהן", "עד", "שלא", "יטביל", "ושלא", "יגעיל", "ושלא", "ילבן", "תני", "חדא", "אסור", "ותניא", "אידך", "מותר"]
def paragraph19 : List String := ["ל\"ק", "הא", "כמאן", "דאמר", "נותן", "טעם", "לפגם", "אסור", "הא", "כמאן", "דאמר", "נותן", "טעם", "לפגם", "מותר"]

def words : List String := paragraph18 ++ paragraph19
abbrev prohibited (adverse strict : Bool) := !adverse || strict

theorem textualCase (a : Bool) :
    ((words.drop 10).take 6 = ["תני", "חדא", "אסור", "ותניא", "אידך", "מותר"] ∧
     (words.drop 27).take 4 = ["נותן", "טעם", "לפגם", "מותר"]) ∧
    (prohibited a true ≠ prohibited a false ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (s : Bool) :
    ((words.drop 20).take 4 = ["נותן", "טעם", "לפגם", "אסור"]) ∧
    (prohibited true s ≠ prohibited false s ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ImpairedFlavorReadings
