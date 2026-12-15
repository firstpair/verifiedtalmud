import VerifiedTalmud.Catalog
/-! 12a:12–14. First flag: the remainder is still inside the courtyard; second: the view, attributed to ר"א, that sprinkling does not help meat that went out. Even on that view, burning helps a lacking remainder that is still inside. ר"א is left unnamed. First flag: the remainder became lacking; second: Rava’s inference that it can still be rendered piggul. Rabbi Ḥiyya omits “or an olive-bulk”, which Rava explains by a remainder that shrank to an olive-bulk. -/
namespace Talmud.RemainderLackingStillInside
open Catalog

def paragraph12 : List String := ["אמר", "ליה", "רבא", "אדרבה", "אפי'", "לר\"א", "דאמר", "אין", "זריקה", "מועלת", "ליוצא", "ה\"מ", "יוצא", "דליתיה", "בפנים", "אבל", "חסרון", "דאיתיה", "בפנים", "מהניא", "ליה", "הקטרה"]
def paragraph13 : List String := ["אמר", "רבא", "מנא", "אמינא", "לה", "דתנן", "הקומץ", "את", "המנחה", "לאכול", "שיריה", "בחוץ", "או", "כזית", "משיריה", "בחוץ", "ותני", "רבי", "חייא", "הקומץ", "את", "המנחה", "ולא", "תני", "או", "כזית"]
def paragraph14 : List String := ["מ\"ט", "לא", "תני", "או", "כזית", "לאו", "כגון", "שחסרו", "שירים", "וקמו", "להו", "אכזית", "וכיון", "דבמתן", "כלי", "בהילוך", "ובהקטרה", "לא", "מתני", "ליה"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev burningEffective (inside eliezerView : Bool) : Bool := inside || !eliezerView
abbrev piggulWith (remainderLacking ravaView : Bool) : Bool := !remainderLacking || ravaView

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["אמר", "ליה", "רבא"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 38).take 3 = ["ותני", "רבי", "חייא"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 15).take 7 = ["אבל", "חסרון", "דאיתיה", "בפנים", "מהניא", "ליה", "הקטרה"]) ∧
    (burningEffective true e = true ∧ burningEffective false true = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (r : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 38).take 10 = ["ותני", "רבי", "חייא", "הקומץ", "את", "המנחה", "ולא", "תני", "או", "כזית"]) ∧
    (piggulWith true true = true ∧ piggulWith false r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.RemainderLackingStillInside
