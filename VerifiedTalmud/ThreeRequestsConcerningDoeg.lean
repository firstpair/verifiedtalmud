import VerifiedTalmud.Catalog
/-! 106b:10. In Yitzhak’s account the second request concerns citing teachings in his name. Track requests in the dialogue with David, without asserting their fulfillment. Separate scholarly children from preservation of Doeg’s own name in the study hall. -/
namespace Talmud.ThreeRequestsConcerningDoeg
open Catalog

def words : List String := ["וא\"ר", "יצחק", "מאי", "דכתיב", "(תהלים", "נב,", "ז)", "גם", "אל", "יתצך", "לנצח", "אמר", "הקב\"ה", "לדוד", "ניתי", "דואג", "לעלמא", "דאתי", "אמר", "לפניו", "גם", "אל", "יתצך", "לנצח", "מאי", "דכתיב", "(תהלים", "נב,", "ז)", "יחתך", "ויסחך", "מאהל", "ושרשך", "מארץ", "חיים", "סלה", "אמר", "הקב\"ה", "לימרו", "שמעתא", "בי", "מדרשא", "משמיה", "אמר", "לפניו", "יחתך", "ויסחך", "מאהל", "ליהוי", "ליה", "בנין", "רבנן", "ושרשך", "מארץ", "חיים", "סלה"]

inductive Request where | futureLife | attribution | learnedChildren deriving DecidableEq
abbrev requests := [Request.futureLife,.attribution,.learnedChildren]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 1).take 1 = ["יצחק"]) else
  if p = «king-david» then decide ((words.drop 13).take 1 = ["לדוד"]) else
  if p = «doeg» then decide ((words.drop 15).take 1 = ["דואג"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yitzhak» = true ∧
     inPassage «king-david» = true ∧
     inPassage «doeg» = true ∧
     (words.drop 14).take 4 = ["ניתי", "דואג", "לעלמא", "דאתי"] ∧
     (words.drop 38).take 5 = ["לימרו", "שמעתא", "בי", "מדרשא", "משמיה"]) ∧
    (requests.take 2 = [.futureLife,.attribution]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yitzhak» = true ∧
     inPassage «king-david» = true ∧
     inPassage «doeg» = true ∧
     (words.drop 48).take 8 = ["ליהוי", "ליה", "בנין", "רבנן", "ושרשך", "מארץ", "חיים", "סלה"]) ∧
    (requests.drop 2 = [.learnedChildren] ∧ requests.Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeRequestsConcerningDoeg
