import VerifiedTalmud.Catalog
/-! 27b:5. Not released. Same. -/
namespace Talmud.NoMeilaNoRelease
open Catalog

def words : List String := ["במזיד", "מאי", "טעמא", "לא", "כיון", "דלאו", "בר", "מעילה", "הוא", "לא", "נפיק", "לחולין", "שלמים", "נמי", "כיון", "דלאו", "בר", "מעילה", "נינהו", "לא", "נפקא", "לחולין"]

abbrev released5316 : Bool := false

theorem textualCase  :
    ((words.drop 4).take 8 = ["כיון", "דלאו", "בר", "מעילה", "הוא", "לא", "נפיק", "לחולין"]) ∧
    (released5316 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 7 = ["שלמים", "נמי", "כיון", "דלאו", "בר", "מעילה", "נינהו"]) ∧
    (released5316 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoMeilaNoRelease
