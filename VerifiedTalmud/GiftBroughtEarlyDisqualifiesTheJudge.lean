import VerifiedTalmud.Catalog
/-! 105b:11–12. He took nothing, yet the gift brought early is enough to sway him; the second flag marks seeing the gift. If one who took nothing, and whose gift was his own, was swayed, all the more one who takes a bribe; the first flag marks taking it. -/
namespace Talmud.GiftBroughtEarlyDisqualifiesTheJudge
open Catalog

def paragraph11 : List String := ["ר'", "ישמעאל", "בר'", "יוסי", "הוה", "רגיל", "אריסיה", "דהוה", "מייתי", "ליה", "כל", "מעלי", "שבתא", "כנתא", "דפירי", "יומא", "חד", "אייתי", "ליה", "בה'", "בשבתא", "א\"ל", "מאי", "שנא", "האידנא", "א\"ל", "דינא", "אית", "לי", "ואמינא", "אגב", "אורחי", "אייתי", "ליה", "למר", "לא", "קביל", "מיניה", "א\"ל", "פסילנא", "לך", "לדינא"]
def paragraph12 : List String := ["אותיב", "זוזא", "דרבנן", "וקדיינין", "ליה", "בהדי", "דקאזיל", "ואתי", "אמר", "אי", "בעי", "טעין", "הכי", "ואי", "בעי", "טעין", "הכי", "אמר", "תיפח", "נפשם", "של", "מקבלי", "שוחד", "ומה", "אני", "שלא", "נטלתי", "ואם", "נטלתי", "שלי", "נטלתי", "כך", "מקבלי", "שוחד", "על", "אחת", "כמה", "וכמה:"]

def words : List String := paragraph11 ++ paragraph12
abbrev swayed (tookBribe sawGift : Bool) := tookBribe || sawGift

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-yose» then decide ((words.drop 1).take 1 = ["ישמעאל"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-yishmael-b-yose» = true ∧
     (words.drop 39).take 3 = ["פסילנא", "לך", "לדינא"]) ∧
    (swayed t true = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yishmael-b-yose» = true ∧
     (words.drop 60).take 5 = ["תיפח", "נפשם", "של", "מקבלי", "שוחד"]) ∧
    (swayed true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.GiftBroughtEarlyDisqualifiesTheJudge
