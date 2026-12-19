import VerifiedTalmud.Catalog
/-! 30b:4–5. Expounded. All day. -/
namespace Talmud.EnactedAndExpounded
open Catalog

def paragraph4 : List String := ["והא", "התקין", "קתני", "מאי", "התקין", "דרש", "והתקין:"]
def paragraph5 : List String := ["מתני׳", "בראשונה", "היו", "מקבלין", "עדות", "החדש", "כל", "היום", "פעם"]

def words : List String := paragraph4 ++ paragraph5
abbrev allDay5291 : Bool := true

theorem textualCase  :
    ((words.drop 3).take 4 = ["מאי", "התקין", "דרש", "והתקין:"]) ∧
    (allDay5291 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 7 = ["בראשונה", "היו", "מקבלין", "עדות", "החדש", "כל", "היום"]) ∧
    (allDay5291 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EnactedAndExpounded
