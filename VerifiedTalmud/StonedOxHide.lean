import VerifiedTalmud.Catalog
/-! 41b:3–6. Hide benefit. Hide. -/
namespace Talmud.StonedOxHide
open Catalog

def paragraph3 : List String := ["והשתא", "דנפקא", "ליה", "איסור", "אכילה", "ואיסור", "הנאה", "מלא", "יאכל", "את", "בשרו", "בעל", "השור", "נקי", "למה", "לי", "להנאת", "עורו", "דסלקא", "דעתך", "אמינא", "בשרו", "הוא", "דאסור", "בהנאה", "אבל", "עורו", "נשתרי", "בהנאה", "קמשמע", "לן", "בעל", "השור", "נקי"]
def paragraph4 : List String := ["ולהנך", "תנאי", "דמפקי", "ליה", "להאי", "בעל", "השור", "נקי", "לדרשה", "אחרינא", "[כדבעינן", "למימר", "קמן]", "הנאת", "עורו", "מנא", "להו"]
def paragraph5 : List String := ["נפקא", "להו", "מאת", "בשרו", "את", "הטפל", "לבשרו", "מאי", "ניהו", "עורו"]
def paragraph6 : List String := ["והאי", "תנא", "את", "לא", "דריש"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6
abbrev hide5013 : Bool := false

theorem textualCase  :
    ((words.drop 16).take 2 = ["להנאת", "עורו"]) ∧
    (hide5013 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 55).take 6 = ["את", "הטפל", "לבשרו", "מאי", "ניהו", "עורו"]) ∧
    (hide5013 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StonedOxHide
