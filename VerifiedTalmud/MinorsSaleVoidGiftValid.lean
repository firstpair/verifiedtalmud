import VerifiedTalmud.Catalog
/-! 156a:1–2. The first flag marks a gift, the second a minor as the giver. The Gemara rejects the money argument: a minor’s sale is void even at a profit. The flags are as before. He gives only to one who benefited him, so the Sages let the gift stand, to encourage people to help orphans. -/
namespace Talmud.MinorsSaleVoidGiftValid
open Catalog

def paragraph1 : List String := ["ולטעמיך", "זבין", "שוי", "חמשא", "בשיתא", "הכי", "נמי", "דזביניה", "זביני"]
def paragraph2 : List String := ["אלא", "קים", "להו", "לרבנן", "דינוקא", "מקרבא", "דעתיה", "גבי", "זוזי", "ואי", "אמרת", "זביניה", "זביני", "זמנין", "דמקרקשי", "ליה", "זוזי", "אזיל", "מזבין", "לכולהו", "נכסי", "דאבוה", "אבל", "גבי", "מתנה", "אי", "לאו", "דהוה", "ליה", "הנאה", "מיניה", "לא", "הוה", "יהיב", "ליה", "מתנה", "אמרו", "רבנן", "תיהוי", "מתנתו", "מתנה", "דלעבידו", "להו", "מילי"]

def words : List String := paragraph1 ++ paragraph2
abbrev transferValid (gift minor : Bool) : Bool := !minor || gift

theorem textualCase  :
    ((words.drop 0).take 9 = ["ולטעמיך", "זבין", "שוי", "חמשא", "בשיתא", "הכי", "נמי", "דזביניה", "זביני"]) ∧
    (transferValid false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (g : Bool) :
    ((words.drop 45).take 8 = ["אמרו", "רבנן", "תיהוי", "מתנתו", "מתנה", "דלעבידו", "להו", "מילי"]) ∧
    (transferValid g true = g) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.MinorsSaleVoidGiftValid
