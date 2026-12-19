import VerifiedTalmud.Catalog
/-! 8b:1–2. Cursed more than cattle. One in three. -/
namespace Talmud.CursedOneInThree
open Catalog

def paragraph1 : List String := ["מי", "כתיב", "מכל", "החיה", "ומכל", "הבהמה", "מכל", "הבהמה", "ומכל", "החיה", "כתיב", "ארור", "הוא", "מבהמה", "שנתקללה", "מחיה"]
def paragraph2 : List String := ["ואימא", "כשם", "שנתקללה", "בהמה", "מחיה", "אחד", "לשלש", "ומאי", "ניהו", "עז", "מחתול", "כך", "נתקלל", "הוא", "מבהמה", "אחד", "לשלש", "דהוה", "ליה", "חמיסר", "ירחי"]

def words : List String := paragraph1 ++ paragraph2
abbrev ratio4575 : Nat := 3

theorem textualCase  :
    ((words.drop 11).take 5 = ["ארור", "הוא", "מבהמה", "שנתקללה", "מחיה"]) ∧
    (ratio4575 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 21).take 6 = ["אחד", "לשלש", "ומאי", "ניהו", "עז", "מחתול"]) ∧
    (ratio4575 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CursedOneInThree
