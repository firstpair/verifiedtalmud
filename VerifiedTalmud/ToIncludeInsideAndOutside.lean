import VerifiedTalmud.Catalog
/-! 69a:1–2. Asked. Two clauses. -/
namespace Talmud.ToIncludeInsideAndOutside
open Catalog

def paragraph1 : List String := ["וליטעמיך", "שלא", "היה", "פסולו", "בקודש", "לאיתויי", "מאי"]
def paragraph2 : List String := ["אלא", "רישא", "לאיתויי", "שחיטת", "קדשים", "בפנים", "סיפא", "לאיתויי", "מליקת", "חולין", "בחוץ"]

def words : List String := paragraph1 ++ paragraph2
abbrev clauses3922 : Nat := 2

theorem textualCase  :
    ((words.drop 0).take 7 = ["וליטעמיך", "שלא", "היה", "פסולו", "בקודש", "לאיתויי", "מאי"]) ∧
    (clauses3922 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 6 = ["אלא", "רישא", "לאיתויי", "שחיטת", "קדשים", "בפנים"]) ∧
    (clauses3922 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ToIncludeInsideAndOutside
