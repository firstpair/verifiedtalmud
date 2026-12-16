import VerifiedTalmud.Catalog
/-! 18b:1. In the comparison, the Temple requires the direct exit. The other case requires waiting. Reversing both context and duration preserves the classification. Holding duration fixed while switching contexts reverses the result. A detour in the Temple corresponds here to immediate withdrawal. -/
namespace Talmud.ReversingTheLongAndShortRoutes
open Catalog

def words : List String := ["ואנן", "במקדש", "תנן", "אלא", "משום", "דלא", "דמי", "ארוכה", "דהכא", "קצרה", "דהתם", "וארוכה", "דהתם", "קצרה", "דהכא"]

abbrev appropriate891 (temple long : Bool) := temple != long

theorem textualCase (context long : Bool) :
    ((words.drop 7).take 4 = ["ארוכה", "דהכא", "קצרה", "דהתם"]) ∧
    (appropriate891 context long = appropriate891 (!context) (!long)) := by
  refine ⟨by decide, ?_⟩
  cases context <;> cases long <;> decide

theorem consequence (long : Bool) :
    ((words.drop 11).take 4 = ["וארוכה", "דהתם", "קצרה", "דהכא"]) ∧
    (appropriate891 true long ≠ appropriate891 false long) := by
  refine ⟨by decide, ?_⟩
  cases long <;> decide

end Talmud.ReversingTheLongAndShortRoutes
