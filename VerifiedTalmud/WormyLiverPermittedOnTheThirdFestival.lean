import VerifiedTalmud.Catalog
/-! 48a:1. The number is the festival pilgrimage; three times they went up to Yavne. On the third festival they permitted it. -/
namespace Talmud.WormyLiverPermittedOnTheThirdFestival
open Catalog

def words : List String := ["שלפוחית", "שלה", "כשרה", "התליע", "כבד", "שלה", "זה", "היה", "מעשה", "ועלו", "עליה", "בני", "עסיא", "ג'", "רגלים", "ליבנה", "לרגל", "שלישי", "התירוה", "להם:"]

abbrev permittedAt (visit : Nat) : Bool := decide (visit ≥ 3)

theorem textualCase  :
    ((words.drop 9).take 4 = ["ועלו", "עליה", "בני", "עסיא"]) ∧
    (permittedAt 1 = false ∧ permittedAt 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 16).take 3 = ["לרגל", "שלישי", "התירוה"]) ∧
    (permittedAt 3 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WormyLiverPermittedOnTheThirdFestival
