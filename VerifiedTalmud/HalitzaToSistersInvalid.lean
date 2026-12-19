import VerifiedTalmud.Catalog
/-! 27a:1. Rivals not exempt. Invalid. -/
namespace Talmud.HalitzaToSistersInvalid
open Catalog

def words : List String := ["חלץ", "לאחיות", "לא", "נפטרו", "צרות", "היכא", "דקיימא", "חליצה", "דשמעון", "חליצה", "כשרה", "חליץ", "לה", "ראובן", "חליצה", "פסולה"]

abbrev exempt5296 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 5 = ["חלץ", "לאחיות", "לא", "נפטרו", "צרות"]) ∧
    (exempt5296 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 5 = ["חליץ", "לה", "ראובן", "חליצה", "פסולה"]) ∧
    (exempt5296 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HalitzaToSistersInvalid
