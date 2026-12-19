import VerifiedTalmud.Catalog
/-! 14b:1–2. Fine. Informed. -/
namespace Talmud.TheyInformedThem
open Catalog

def paragraph1 : List String := ["אי", "אמרת", "בשלמא", "דמודעי", "להו", "משום", "הכי", "לא", "נמנעו", "אלא", "אי", "אמרת", "דלא", "מודעי", "להו", "בשלמא", "ב\"ש", "מב\"ה", "לא", "נמנעו", "דטמאות", "דב\"ה", "לב\"ש", "טהרות", "נינהו"]
def paragraph2 : List String := ["אלא", "ב\"ה", "מב\"ש", "למה", "לא", "נמנעו", "טהרות", "דב\"ש", "לב\"ה", "טמאות", "נינהו", "אלא", "לאו", "דמודעי", "להו", "שמע", "מינה"]

def words : List String := paragraph1 ++ paragraph2
abbrev informed4412 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 5 = ["אי", "אמרת", "בשלמא", "דמודעי", "להו"]) ∧
    (informed4412 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 36).take 6 = ["אלא", "לאו", "דמודעי", "להו", "שמע", "מינה"]) ∧
    (informed4412 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheyInformedThem
