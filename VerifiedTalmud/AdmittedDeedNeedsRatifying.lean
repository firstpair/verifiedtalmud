import VerifiedTalmud.Catalog
/-! 78b:8. A true flag marks a deed that has been paid. The first flag is the first tanna’s view that it must be ratified; Rabbi Yehuda holds it need not. -/
namespace Talmud.AdmittedDeedNeedsRatifying
open Catalog

def words : List String := ["אביי", "אמר", "דכולי", "עלמא", "אסור", "לשהות", "שטר", "פרוע", "והכא", "במודה", "בשטר", "שכתבו", "שצריך", "לקיימו", "קמיפלגי", "תנא", "קמא", "סבר", "מודה", "בשטר", "שכתבו", "צריך", "לקיימו", "ורבי", "יהודה", "סבר", "מודה", "בשטר", "שכתבו", "אין", "צריך", "לקיימו", "ומאי", "עד", "שלא", "פרעו", "ומשפרעו"]

abbrev mayKeep (paid : Bool) := !paid
abbrev usable (needsRatifying ratified : Bool) := !needsRatifying || ratified

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 1 = ["אביי"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 24).take 1 = ["יהודה"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 2).take 6 = ["דכולי", "עלמא", "אסור", "לשהות", "שטר", "פרוע"]) ∧
    (mayKeep p = true ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (r : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 18).take 5 = ["מודה", "בשטר", "שכתבו", "צריך", "לקיימו"]) ∧
    (usable false r = true ∧ (usable true r = true ↔ r = true)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.AdmittedDeedNeedsRatifying
