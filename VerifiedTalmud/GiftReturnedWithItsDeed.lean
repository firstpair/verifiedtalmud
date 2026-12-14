import VerifiedTalmud.Catalog
/-! 169a:1–2. The first flag marks Rabban Shimon ben Gamliel’s view, the second that the deed was returned. He holds the gift returns; the Rabbis that it stands. He is taken as rabban-shimon-b-gamliel-(ii), the Tanna of the baraita. The replacement deed is written without its guarantee. -/
namespace Talmud.GiftReturnedWithItsDeed
open Catalog

def paragraph1 : List String := ["רבן", "שמעון", "בן", "גמליאל", "אומר", "אף", "שטרי", "מקח", "וממכר", "אין", "כותבין", "וכן", "היה", "רבן", "שמעון", "בן", "גמליאל", "אומר", "הנותן", "מתנה", "לחברו", "והחזיר", "לו", "את", "השטר", "חזרה", "מתנתו", "וחכמים", "אומרים", "מתנתו", "קיימת"]
def paragraph2 : List String := ["אמר", "מר", "חוץ", "מאחריות", "שבו", "מאי", "טעמא"]

def words : List String := paragraph1 ++ paragraph2
abbrev giftReturns (rsbgView deedReturned : Bool) : Bool := rsbgView && deedReturned
abbrev rewritten (guarantee : Bool) : Bool := !guarantee

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 11).take 7 = ["וכן", "היה", "רבן", "שמעון", "בן", "גמליאל", "אומר"]) else
  false

theorem textualCase (r d : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 18).take 13 = ["הנותן", "מתנה", "לחברו", "והחזיר", "לו", "את", "השטר", "חזרה", "מתנתו", "וחכמים", "אומרים", "מתנתו", "קיימת"]) ∧
    (giftReturns r d = true ↔ (r = true ∧ d = true)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases d <;> decide

theorem consequence  :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 31).take 7 = ["אמר", "מר", "חוץ", "מאחריות", "שבו", "מאי", "טעמא"]) ∧
    (rewritten true = false ∧ rewritten false = true ∧ giftReturns true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GiftReturnedWithItsDeed
