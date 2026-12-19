import VerifiedTalmud.Catalog
/-! 4b:3. Already. Do not delay. -/
namespace Talmud.DoNotDelay
open Catalog

def words : List String := ["מאי", "טעמא", "דתנא", "קמא", "מכדי", "מינייהו", "סליק", "למה", "לי", "למהדר", "ומיכתב", "(דברים", "טז,", "טז)", "בחג", "המצות", "ובחג", "השבועות", "ובחג", "הסוכות", "שמע", "מינה", "לבל", "תאחר"]

abbrev delay4223 : Bool := true

theorem textualCase  :
    ((words.drop 4).take 3 = ["מכדי", "מינייהו", "סליק"]) ∧
    (delay4223 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 20).take 4 = ["שמע", "מינה", "לבל", "תאחר"]) ∧
    (delay4223 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DoNotDelay
