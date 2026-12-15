import VerifiedTalmud.Catalog
/-! 48a:9–10. She is liable because she entered without permission; with permission she would be exempt. The flags mark permission and injury. Baking needs privacy, so the owners leave the courtyard and the duty to guard rests on her; grinding needs none, so the duty stays with them. The flags mark the need for privacy and baking. -/
namespace Talmud.GrindingWheatInTheHomeownersHouse
open Catalog

def paragraph9 : List String := ["ומאי", "שנא", "מהאשה", "שנכנסה", "לטחון", "חטין", "אצל", "בעל", "הבית", "שלא", "ברשות", "ואכלתן", "בהמתו", "של", "בעל", "הבית", "פטור", "ואם", "הוזקה", "חייבת", "טעמא", "שלא", "ברשות", "הא", "ברשות", "פטור"]
def paragraph10 : List String := ["אמרי", "לטחון", "חטים", "כיון", "דלא", "בעיא", "צניעותא", "מידי", "לא", "בעי", "מסלקי", "מרוותא", "דחצר", "נפשייהו", "ועליה", "דידיה", "רמי", "נטירותא", "אבל", "למיפא", "כיון", "דבעיא", "היא", "צניעותא", "מרוותא", "דחצר", "מסלקי", "נפשייהו", "הלכך", "עלה", "דידה", "רמיא", "נטירותא:"]

def words : List String := paragraph9 ++ paragraph10
abbrev womanLiable (permission injured : Bool) : Bool := injured && !permission
abbrev guardOnHer (needsPrivacy : Bool) (baking : Bool) : Bool := needsPrivacy && baking

theorem textualCase (i p : Bool) :
    ((words.drop 17).take 9 = ["ואם", "הוזקה", "חייבת", "טעמא", "שלא", "ברשות", "הא", "ברשות", "פטור"]) ∧
    (womanLiable false true = true ∧ womanLiable true i = false ∧ womanLiable p false = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases p <;> decide

theorem consequence (b : Bool) :
    ((words.drop 54).take 5 = ["הלכך", "עלה", "דידה", "רמיא", "נטירותא:"]) ∧
    (guardOnHer true true = true ∧ guardOnHer false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.GrindingWheatInTheHomeownersHouse
