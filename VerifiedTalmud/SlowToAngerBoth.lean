import VerifiedTalmud.Catalog
/-! 50b:1. Long-suffering. Righteous and wicked. -/
namespace Talmud.SlowToAngerBoth
open Catalog

def words : List String := ["(שמות", "לד,", "ו)", "ארך", "אפים", "ולא", "כתיב", "ארך", "אף", "ארך", "אפים", "לצדיקים", "ולרשעים:"]

abbrev both5217 : Bool := true

theorem textualCase  :
    ((words.drop 3).take 6 = ["ארך", "אפים", "ולא", "כתיב", "ארך", "אף"]) ∧
    (both5217 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 4 = ["ארך", "אפים", "לצדיקים", "ולרשעים:"]) ∧
    (both5217 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SlowToAngerBoth
