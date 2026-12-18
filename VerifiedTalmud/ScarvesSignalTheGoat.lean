import VerifiedTalmud.Catalog
/-! 68b:7. The flag says whether scarves were waved. Platforms and waving scarves. -/
namespace Talmud.ScarvesSignalTheGoat
open Catalog

def words : List String := ["מתני׳", "אמרו", "לו", "לכהן", "גדול", "הגיע", "שעיר", "למדבר", "ומניין", "היו", "יודעין", "שהגיע", "שעיר", "למדבר", "דירכאות", "היו", "עושין", "ומניפין", "בסודרין", "ויודעין", "שהגיע", "שעיר", "למדבר"]

abbrev known2842 (scarves : Bool) : Bool := scarves

theorem textualCase  :
    ((words.drop 8).take 6 = ["ומניין", "היו", "יודעין", "שהגיע", "שעיר", "למדבר"]) ∧
    (known2842 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 5 = ["דירכאות", "היו", "עושין", "ומניפין", "בסודרין"]) ∧
    (known2842 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ScarvesSignalTheGoat
