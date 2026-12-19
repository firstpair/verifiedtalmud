import VerifiedTalmud.Catalog
/-! 6a:1–2. The flag says whether placed; liable. Exempt place. -/
namespace Talmud.CarryingInPublicDomain
open Catalog

def paragraph1 : List String := ["מידי", "דהוה", "אמעביר", "חפץ", "ברה\"ר", "התם", "לאו", "אע\"ג", "דכמה", "דנקיט", "ליה", "ואזיל", "פטור", "כי", "מנח", "לי'", "חייב", "ה\"נ", "ל\"ש"]
def paragraph2 : List String := ["מי", "דמי", "התם", "כל", "היכא", "דמנח", "ליה", "מקום", "חיוב", "הוא", "הכא", "אי", "מנח", "ליה", "בסטיו", "מקום", "פטור", "הוא"]

def words : List String := paragraph1 ++ paragraph2
abbrev liable4766 (placed : Bool) : Bool := placed

theorem textualCase  :
    ((words.drop 13).take 6 = ["כי", "מנח", "לי'", "חייב", "ה\"נ", "ל\"ש"]) ∧
    (liable4766 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 29).take 8 = ["הכא", "אי", "מנח", "ליה", "בסטיו", "מקום", "פטור", "הוא"]) ∧
    (liable4766 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CarryingInPublicDomain
