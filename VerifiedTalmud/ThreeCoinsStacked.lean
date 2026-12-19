import VerifiedTalmud.Catalog
/-! 25a:1. Announce. Announce. -/
namespace Talmud.ThreeCoinsStacked
open Catalog

def words : List String := ["שלשה", "מטבעות", "זה", "על", "גב", "זה", "כריכות", "ברה\"י", "וככרות", "של", "בעה\"ב", "וגיזי", "צמר", "הלקוחין", "מבית", "האומן", "כדי", "יין", "וכדי", "שמן", "הרי", "אלו", "חייב", "להכריז:"]

abbrev announce4173 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 6 = ["שלשה", "מטבעות", "זה", "על", "גב", "זה"]) ∧
    (announce4173 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 16).take 8 = ["כדי", "יין", "וכדי", "שמן", "הרי", "אלו", "חייב", "להכריז:"]) ∧
    (announce4173 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeCoinsStacked
