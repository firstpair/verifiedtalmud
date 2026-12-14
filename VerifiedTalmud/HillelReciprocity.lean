import VerifiedTalmud.Catalog
/-! 53a:3–4. The flag records whether the person comes. The response mirrors it. The saying applies measure for measure to one who drowned another. It makes no claim about other victims. -/
namespace Talmud.HillelReciprocity
open Catalog

def paragraph3 : List String := ["תניא", "אמרו", "עליו", "על", "הלל", "הזקן", "כשהיה", "שמח", "בשמחת", "בית", "השואבה", "אמר", "כן", "אם", "אני", "כאן", "הכל", "כאן", "ואם", "איני", "כאן", "מי", "כאן", "הוא", "היה", "אומר", "כן", "למקום", "שאני", "אוהב", "שם", "רגלי", "מוליכות", "אותי", "אם", "תבא", "אל", "ביתי", "אני", "אבא", "אל", "ביתך", "אם", "אתה", "לא", "תבא", "אל", "ביתי", "אני", "לא", "אבא", "אל", "ביתך", "שנאמר", "(שמות", "כ,", "כד)", "בכל", "המקום", "אשר", "אזכיר", "את", "שמי", "אבא", "אליך", "וברכתיך"]
def paragraph4 : List String := ["אף", "הוא", "ראה", "גלגולת", "אחת", "שצפה", "על", "פני", "המים", "אמר", "לה", "על", "דאטפת", "אטפוך", "ומטיפיך", "יטופון", "אמר", "רבי", "יוחנן", "רגלוהי", "דבר", "איניש", "אינון", "ערבין", "ביה", "לאתר", "דמיתבעי", "תמן", "מובילין", "יתיה"]

def words : List String := paragraph3 ++ paragraph4
abbrev reply (come : Bool) := come
abbrev drowned (drowner : Bool) := drowner

def inPassage (p : Person) : Bool :=
  if p = «hillel» then decide ((words.drop 4).take 1 = ["הלל"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 84).take 1 = ["יוחנן"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «hillel» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 34).take 8 = ["אם", "תבא", "אל", "ביתי", "אני", "אבא", "אל", "ביתך"] ∧
     (words.drop 42).take 11 = ["אם", "אתה", "לא", "תבא", "אל", "ביתי", "אני", "לא", "אבא", "אל", "ביתך"]) ∧
    (reply a = reply b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (d : Bool) :
    (inPassage «hillel» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 77).take 5 = ["על", "דאטפת", "אטפוך", "ומטיפיך", "יטופון"]) ∧
    (drowned d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.HillelReciprocity
