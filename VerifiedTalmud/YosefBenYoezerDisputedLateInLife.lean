import VerifiedTalmud.Catalog
/-! 16a:1–2. The first flag marks the dispute over placing hands on a Festival peace-offering, the second a sin. Rav Yosef says the flaw is that dispute, not any sin. The first flag marks that he took part in the dispute, the second that he did so at the end of his years, when his heart had weakened. The Hebrew spells יוסף בן יועזר; he is the catalog’s yose-b-yoezer (Yosei ben Yo’ezer), one of the first Pair. -/
namespace Talmud.YosefBenYoezerDisputedLateInLife
open Catalog

def paragraph1 : List String := ["אמר", "רב", "יוסף", "דופי", "של", "סמיכה", "קתני"]
def paragraph2 : List String := ["והא", "יוסף", "בן", "יועזר", "גופיה", "מיפליג", "פליג", "בסמיכה", "כי", "איפליג", "בה", "בסוף", "שניה", "דבצר", "ליבא"]

def words : List String := paragraph1 ++ paragraph2
abbrev flawKind (disputeOnSemikha sin : Bool) : Bool := disputeOnSemikha && !sin
abbrev flawless (disputed lateInLife : Bool) : Bool := !disputed || lateInLife

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 1).take 2 = ["רב", "יוסף"]) else
  if p = «yose-b-yoezer» then decide ((words.drop 8).take 3 = ["יוסף", "בן", "יועזר"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «yose-b-yoezer» = true ∧
     (words.drop 3).take 4 = ["דופי", "של", "סמיכה", "קתני"]) ∧
    (flawKind true false = true ∧ flawKind d true = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (l : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «yose-b-yoezer» = true ∧
     (words.drop 15).take 7 = ["כי", "איפליג", "בה", "בסוף", "שניה", "דבצר", "ליבא"]) ∧
    (flawless true l = l ∧ flawless false l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.YosefBenYoezerDisputedLateInLife
