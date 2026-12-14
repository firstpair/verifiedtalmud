import VerifiedTalmud.Catalog
/-! 60a:23–24. The first flag marks words that raise the prospect of his death, the second Abaye’s view. The baraita includes the line about death as atonement. As Reish Lakish said and as was taught in the name of Rabbi Yosei (the Tanna), one should never open his mouth to Satan. -/
namespace Talmud.OpeningTheMouthToSatan
open Catalog

def paragraph23 : List String := ["ת\"ר", "הנכנס", "לבית", "המרחץ", "אומר", "יהי", "רצון", "מלפניך", "יי'", "אלהי", "שתצילני", "מזה", "ומכיוצא", "בו", "ואל", "יארע", "בי", "דבר", "קלקלה", "ועון", "ואם", "יארע", "בי", "דבר", "קלקלה", "ועון", "תהא", "מיתתי", "כפרה", "לכל", "עונותי"]
def paragraph24 : List String := ["אמר", "אביי", "לא", "לימא", "אינש", "הכי", "דלא", "לפתח", "פומיה", "לשטן", "דאמר", "ר\"ל", "וכן", "תנא", "משמיה", "דר'", "יוסי", "לעולם", "אל", "יפתח", "אדם", "פיו", "לשטן"]

def words : List String := paragraph23 ++ paragraph24
abbrev fitPrayer (raisesDeath abayeView : Bool) : Bool := !(raisesDeath && abayeView)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 32).take 1 = ["אביי"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 42).take 1 = ["ר\"ל"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 46).take 2 = ["דר'", "יוסי"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 26).take 5 = ["תהא", "מיתתי", "כפרה", "לכל", "עונותי"]) ∧
    (fitPrayer true false = true ∧ fitPrayer false a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 48).take 6 = ["לעולם", "אל", "יפתח", "אדם", "פיו", "לשטן"]) ∧
    (fitPrayer true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OpeningTheMouthToSatan
