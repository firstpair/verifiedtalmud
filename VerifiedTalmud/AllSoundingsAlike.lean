import VerifiedTalmud.Catalog
/-! 34a:1. The flag says whether it is in the seventh month. All alike. -/
namespace Talmud.AllSoundingsAlike
open Catalog

def words : List String := ["שאין", "ת\"ל", "בחדש", "השביעי", "ומה", "ת\"ל", "בחדש", "השביעי", "שיהו", "כל", "תרועות", "החדש", "השביעי", "זה", "כזה"]

abbrev alike3257 (seventhMonth : Bool) : Bool := seventhMonth

theorem textualCase  :
    ((words.drop 4).take 4 = ["ומה", "ת\"ל", "בחדש", "השביעי"]) ∧
    (alike3257 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 7 = ["שיהו", "כל", "תרועות", "החדש", "השביעי", "זה", "כזה"]) ∧
    (alike3257 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AllSoundingsAlike
