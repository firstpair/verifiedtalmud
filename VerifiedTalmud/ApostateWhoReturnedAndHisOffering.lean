import VerifiedTalmud.Catalog
/-! 7a:15–16. The first flag marks the offering set aside, the second the apostasy. Once rejected, the offering stays rejected, as Ulla reports in Rabbi Yoḥanan’s name. The first flag marks a man still fit for atonement; the second marks that he wants his sin offering to atone. The Gemara concludes that “those who do not repent” say: let my sin offering not atone for me. -/
namespace Talmud.ApostateWhoReturnedAndHisOffering
open Catalog

def paragraph15 : List String := ["אלא", "כי", "הא", "דעולא", "א\"ר", "יוחנן", "אכל", "חלב", "והפריש", "קרבן", "והמיר", "דתו", "וחזר", "בו", "הואיל", "ונדחה", "ידחה"]
def paragraph16 : List String := ["נהי", "דאידחי", "קרבן", "גברא", "בר", "כפרה", "הוא", "אלא", "שבין", "דאמר", "יכפר", "עלי", "חטאתי", "שאין", "שבין", "דאמר", "לא", "תכפר", "עלי", "חטאתי", "ש\"מ"]

def words : List String := paragraph15 ++ paragraph16
abbrev offeringRejected (separated apostatized : Bool) := separated && apostatized
abbrev manAtoned (fitForAtonement wantsAtonement : Bool) := fitForAtonement && wantsAtonement

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 1).take 3 = ["כי", "הא", "דעולא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 3 = ["יוחנן", "אכל", "חלב"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 14).take 3 = ["הואיל", "ונדחה", "ידחה"]) ∧
    (offeringRejected true a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (w : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 17).take 7 = ["נהי", "דאידחי", "קרבן", "גברא", "בר", "כפרה", "הוא"]) ∧
    (manAtoned true w = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.ApostateWhoReturnedAndHisOffering
