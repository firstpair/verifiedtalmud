import VerifiedTalmud.Catalog
/-! 10a:15. Another leniency. Not at all. -/
namespace Talmud.LeniencyOnLeniency
open Catalog

def words : List String := ["אי", "נמי", "לאידך", "גיסא", "פסי", "ביראות", "דאקילת", "בהו", "חד", "קולא", "אקיל", "בהו", "קולא", "אחרינא", "מבוי", "כלל", "כלל", "לא"]

abbrev alley4194 : Bool := false

theorem textualCase  :
    ((words.drop 4).take 10 = ["פסי", "ביראות", "דאקילת", "בהו", "חד", "קולא", "אקיל", "בהו", "קולא", "אחרינא"]) ∧
    (alley4194 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 4 = ["מבוי", "כלל", "כלל", "לא"]) ∧
    (alley4194 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LeniencyOnLeniency
