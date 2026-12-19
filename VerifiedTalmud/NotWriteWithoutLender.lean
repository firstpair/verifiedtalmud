import VerifiedTalmud.Catalog
/-! 13a:6. Not written. None. -/
namespace Talmud.NotWriteWithoutLender
open Catalog

def words : List String := ["משום", "דקשיא", "ליה", "כיון", "דאמרת", "בשטרי", "דלאו", "הקנאה", "כי", "ליתיה", "למלוה", "בהדיה", "לא", "כתבינן", "ליכא", "למיחש", "דאקרי", "וכתוב"]

abbrev concern5575 : Bool := false

theorem textualCase  :
    ((words.drop 8).take 6 = ["כי", "ליתיה", "למלוה", "בהדיה", "לא", "כתבינן"]) ∧
    (concern5575 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 4 = ["ליכא", "למיחש", "דאקרי", "וכתוב"]) ∧
    (concern5575 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NotWriteWithoutLender
