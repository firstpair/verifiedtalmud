import VerifiedTalmud.Catalog
/-! 120a:14. Slaughter stands alone; flaying and cutting, blood that permits and makes piggul, blemishes and time come in pairs, so seven rules in all. The numbers are the single and paired entries. Four entries: one single rule and three pairs, ending with blemishes and time. -/
namespace Talmud.RulesSharedByGreatAndSmallAltars
open Catalog

def words : List String := ["דברים", "ששוותה", "במה", "גדולה", "לבמה", "קטנה", "שחיטה", "בבמה", "גדולה", "וקטנה", "הפשט", "וניתוח", "בגדולה", "וקטנה", "דם", "מתיר", "ומפגל", "בגדולה", "וקטנה", "מומין", "וזמן", "בגדולה", "וקטנה"]

abbrev singles : Nat := 1
abbrev doubles : Nat := 3

theorem textualCase (n : Nat) :
    ((words.drop 6).take 4 = ["שחיטה", "בבמה", "גדולה", "וקטנה"]) ∧
    (singles + 2 * doubles + n = 7 + n) := by
  refine ⟨by decide, ?_⟩
  unfold singles doubles
  omega

theorem consequence (n : Nat) :
    ((words.drop 19).take 4 = ["מומין", "וזמן", "בגדולה", "וקטנה"]) ∧
    (singles + doubles + n = 4 + n) := by
  refine ⟨by decide, ?_⟩
  unfold singles doubles
  omega

end Talmud.RulesSharedByGreatAndSmallAltars
