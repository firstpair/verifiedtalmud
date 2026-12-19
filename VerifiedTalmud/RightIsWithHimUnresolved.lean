import VerifiedTalmud.Catalog
/-! 44b:11. Asked. Unresolved. -/
namespace Talmud.RightIsWithHimUnresolved
open Catalog

def words : List String := ["ותיבעי", "למאן", "דאמר", "הדין", "עמו", "כיון", "דהדין", "עמו", "כדידיה", "דמו", "או", "דלמא", "כיון", "דלא", "קני", "ליה", "לגופיה", "כדידה", "דמו", "תיקו:"]

abbrev resolved3772 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 5 = ["ותיבעי", "למאן", "דאמר", "הדין", "עמו"]) ∧
    (resolved3772 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 8 = ["כיון", "דלא", "קני", "ליה", "לגופיה", "כדידה", "דמו", "תיקו:"]) ∧
    (resolved3772 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RightIsWithHimUnresolved
