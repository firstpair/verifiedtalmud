import VerifiedTalmud.Catalog
/-! 44b:8. Excluded. Exempt. -/
namespace Talmud.ConvertsExcludedFromSlander
open Catalog

def words : List String := ["אי", "אמרת", "בשלמא", "כי", "האי", "גוונא", "בישראל", "מיחייב", "היינו", "דאיצטריך", "קרא", "למעוטי", "גרים", "אלא", "אי", "אמרת", "בישראל", "כה\"ג", "פטור", "השתא", "בישראל", "פטור", "בגרים", "מיבעיא"]

abbrev exempt4853 : Bool := true

theorem textualCase  :
    ((words.drop 8).take 5 = ["היינו", "דאיצטריך", "קרא", "למעוטי", "גרים"]) ∧
    (exempt4853 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 19).take 5 = ["השתא", "בישראל", "פטור", "בגרים", "מיבעיא"]) ∧
    (exempt4853 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ConvertsExcludedFromSlander
