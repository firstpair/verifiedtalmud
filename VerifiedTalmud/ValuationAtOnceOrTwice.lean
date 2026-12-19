import VerifiedTalmud.Catalog
/-! 20a:1–2. Asked. Asked. -/
namespace Talmud.ValuationAtOnceOrTwice
open Catalog

def paragraph1 : List String := ["בחד", "זימנא", "אמדינן", "ליה", "או", "דלמא", "כיון", "דבזה", "אחר", "זה", "נדר", "תרי", "זימני", "אמדינן", "ליה"]
def paragraph2 : List String := ["ואם", "תמצא", "לומר", "כיון", "דבזה", "אחר", "זה", "נדר", "תרי", "זימני", "אמדינן", "ליה", "אמר", "שני", "דמי", "עלי", "בבת", "אחת", "מהו", "הכא", "ודאי", "בבת", "אחת", "נדר", "בבת", "אחת", "אמדינן", "ליה", "או", "דלמא", "כיון", "דקאמר", "שני", "כזה", "אחר", "זה", "דמי"]

def words : List String := paragraph1 ++ paragraph2
abbrev resolved3918 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 4 = ["בחד", "זימנא", "אמדינן", "ליה"]) ∧
    (resolved3918 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 27).take 7 = ["אמר", "שני", "דמי", "עלי", "בבת", "אחת", "מהו"]) ∧
    (resolved3918 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ValuationAtOnceOrTwice
