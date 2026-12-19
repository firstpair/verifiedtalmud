import VerifiedTalmud.Catalog
/-! 58a:5. Romans held a seal. Israelites were tied to their beds. -/
namespace Talmud.RomansSealRing
open Catalog

def words : List String := ["מעיקרא", "חשיבי", "דרומאי", "הוו", "נקטי", "בליונא", "דגושפנקא", "ומשמשי", "ערסייהו", "מכאן", "ואילך", "מייתו", "בני", "ישראל", "ואסרי", "בכרעי", "דפורייהו", "ומשמשי"]

abbrev captives3642 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 7 = ["מעיקרא", "חשיבי", "דרומאי", "הוו", "נקטי", "בליונא", "דגושפנקא"]) ∧
    (captives3642 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 8 = ["מכאן", "ואילך", "מייתו", "בני", "ישראל", "ואסרי", "בכרעי", "דפורייהו"]) ∧
    (captives3642 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RomansSealRing
