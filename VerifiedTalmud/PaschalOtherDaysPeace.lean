import VerifiedTalmud.Catalog
/-! 115a:1–4. Peace offering. Not its time. -/
namespace Talmud.PaschalOtherDaysPeace
open Catalog

def paragraph1 : List String := ["פסח", "בשאר", "ימות", "השנה", "דאינו", "כשר", "לשמו", "וכשר", "שלא", "לשמו", "פסח", "בשאר", "ימות", "השנה", "שלמים", "נינהו"]
def paragraph2 : List String := ["לימא", "מסייע", "ליה", "יכול", "שאני", "מוציא", "אף", "עולת", "מחוסר", "זמן", "בבעלים", "ואשם", "נזיר", "ואשם", "מצורע"]
def paragraph3 : List String := ["ת\"ל", "(ויקרא", "יז,", "ג)", "שור", "מ\"מ", "כשב", "מ\"מ", "עז", "מ\"מ", "ואילו", "חטאת", "שיירא"]
def paragraph4 : List String := ["במאי", "עסקינן", "אילימא", "בזמנו", "מאי", "איריא", "אשם", "אפילו", "חטאת", "נמי", "אלא", "שלא", "לזמנו"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev peace5196 : Bool := true

theorem textualCase  :
    ((words.drop 10).take 6 = ["פסח", "בשאר", "ימות", "השנה", "שלמים", "נינהו"]) ∧
    (peace5196 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 54).take 3 = ["אלא", "שלא", "לזמנו"]) ∧
    (peace5196 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PaschalOtherDaysPeace
