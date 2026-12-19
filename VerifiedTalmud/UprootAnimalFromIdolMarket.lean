import VerifiedTalmud.Catalog
/-! 13a:4–5. Hamstrung. Benefits idol. -/
namespace Talmud.UprootAnimalFromIdolMarket
open Catalog

def paragraph4 : List String := ["מכאן", "אמרו", "הנושא", "ונותן", "בשוק", "של", "עבודת", "כוכבים", "בהמה", "תיעקר", "פירות", "כסות", "וכלים", "ירקבו", "מעות", "וכלי", "מתכות", "יוליכם", "לים", "המלח", "ואיזהו", "עיקור", "המנשר", "פרסותיה", "מן", "הארכובה", "ולמטה"]
def paragraph5 : List String := ["קתני", "מיהת", "יניח", "נמצא", "נהנה", "לא", "יניח", "נמצא", "מהנה"]

def words : List String := paragraph4 ++ paragraph5
abbrev benefit5268 : Bool := false

theorem textualCase  :
    ((words.drop 8).take 6 = ["בהמה", "תיעקר", "פירות", "כסות", "וכלים", "ירקבו"]) ∧
    (benefit5268 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 32).take 4 = ["לא", "יניח", "נמצא", "מהנה"]) ∧
    (benefit5268 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UprootAnimalFromIdolMarket
