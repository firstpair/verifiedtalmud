import VerifiedTalmud.Catalog
/-! 41a:1. The flag says whether novelot temara are windfall dates. It remains difficult. -/
namespace Talmud.WindfallDates
open Catalog

def words : List String := ["בשלמא", "למ\"ד", "תמרי", "דזיקא", "היינו", "דהכא", "קרי", "לה", "נובלות", "סתמא", "והתם", "קרי", "לה", "תמרה", "אלא", "למ\"ד", "בושלי", "כמרא", "ניתני", "אידי", "ואידי", "נובלות", "תמרה", "או", "אידי", "ואידי", "נובלות", "סתמא", "קשיא:"]

abbrev consistent2892 (windfall : Bool) : Bool := windfall

theorem textualCase  :
    ((words.drop 0).take 4 = ["בשלמא", "למ\"ד", "תמרי", "דזיקא"]) ∧
    (consistent2892 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 28).take 1 = ["קשיא:"]) ∧
    (consistent2892 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WindfallDates
