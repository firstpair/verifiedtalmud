import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 74b:12–14. The flags record whether local custom has the sharecropper supply the seed and whether he has already gone down to the field. Where he supplies the seed he can still be removed, so the loan is no added profit. The same definition. Where the owner supplies the seed, a sharecropper who has gone down cannot be removed, so the loan is forbidden; before he goes down it is permitted. -/
namespace Talmud.SharecropperSeedCustom
open Catalog

def paragraph12 : List String := ["גמ׳", "תנו", "רבנן", "מלוה", "אדם", "את", "אריסיו", "חטים", "בחטים", "לזרע", "בד\"א", "שלא", "ירד", "אבל", "ירד", "אסור", "מאי", "שנא", "תנא", "דידן", "דלא", "קא", "מפליג", "בין", "ירד", "ובין", "לא", "ירד", "ומאי", "שנא", "תנא", "ברא", "דקא", "מפליג", "בין", "ירד", "ובין", "לא", "ירד"]
def paragraph13 : List String := ["אמר", "רבא", "ר'", "אידי", "אסברה", "ניהלי", "באתרא", "דתנא", "דידן", "אריסא", "יהיב", "ביזרא", "בין", "ירד", "ובין", "לא", "ירד", "כמה", "דלא", "יהיב", "ביזרא", "מצי", "מסליק", "ליה", "וכי", "קא", "נחית", "לבציר", "מהכי", "קא", "נחית"]
def paragraph14 : List String := ["באתרא", "דתנא", "ברא", "מרי", "ארעא", "יהיב", "ביזרא", "אי", "לא", "ירד", "דמצי", "מסליק", "ליה", "כי", "קא", "נחית", "לבציר", "מהכי", "קא", "נחית", "אי", "ירד", "דלא", "מצי", "מסליק", "ליה", "אסור"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev mayLend (tenantGivesSeed wentDown : Bool) := tenantGivesSeed || !wentDown

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 39).take 2 = ["אמר", "רבא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «idi-on-sharecropper-seed» then decide ((paragraph13.drop 2).take 2 = ["ר'", "אידי"]) else
  false

theorem textualCase (w : Bool) :
    (participant «idi-on-sharecropper-seed» = true) ∧
    ((inPassage «rava» = true ∧
     (words.drop 45).take 6 = ["באתרא", "דתנא", "דידן", "אריסא", "יהיב", "ביזרא"]) ∧
    (mayLend true w = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (g w : Bool) :
    (participant «idi-on-sharecropper-seed» = true) ∧
    ((inPassage «rava» = true ∧
     (words.drop 90).take 7 = ["אי", "ירד", "דלא", "מצי", "מסליק", "ליה", "אסור"]) ∧
    (mayLend g w = false ↔ g = false ∧ w = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases g <;> cases w <;> decide

end Talmud.SharecropperSeedCustom
