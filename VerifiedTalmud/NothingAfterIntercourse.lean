import VerifiedTalmud.Catalog
/-! 53a:5–6. The first flag marks a levirate intercourse already done, the second a later act such as a maamar or a get. After intercourse no later act has effect. The first flag marks two brothers-in-law, the second a single widow. Ben Azzai allows a second maamar only then, so the mishna does not follow him. -/
namespace Talmud.NothingAfterIntercourse
open Catalog

def paragraph5 : List String := ["חלץ", "ועשה", "מאמר", "ונתן", "גט", "ובעל", "וכו':", "וניתני", "נמי", "אין", "אחר", "ביאה", "כלום", "אביי", "ורבא", "דאמרי", "תרוייהו", "תני", "אין", "אחר", "ביאה", "כלום", "ותנא", "דידן", "התרת", "יבמה", "לשוק", "עדיפא", "ליה:"]
def paragraph6 : List String := ["אחד", "יבמה", "אחת", "אחד", "שתי", "יבמות:", "מתני'", "דלא", "כבן", "עזאי", "דתניא", "בן", "עזאי", "אומר", "יש", "מאמר", "אחר", "מאמר", "בשני", "יבמין", "ויבמה", "אחת", "ואין", "מאמר", "אחר", "מאמר", "בשתי", "יבמות", "ויבם", "אחד:"]

def words : List String := paragraph5 ++ paragraph6
abbrev effectAfter (intercourseDone laterAct : Bool) := !intercourseDone && laterAct
abbrev maamarAfterMaamar (twoBrothers oneWidow : Bool) := twoBrothers && oneWidow

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 13).take 2 = ["אביי", "ורבא"]) else
  if p = «rava» then decide ((words.drop 14).take 2 = ["ורבא", "דאמרי"]) else
  if p = «shimon-b-azzai» then decide ((words.drop 40).take 3 = ["בן", "עזאי", "אומר"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «shimon-b-azzai» = true ∧
     (words.drop 17).take 5 = ["תני", "אין", "אחר", "ביאה", "כלום"]) ∧
    (effectAfter true l = false ∧ effectAfter false l = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (t w : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «shimon-b-azzai» = true ∧
     (words.drop 43).take 8 = ["יש", "מאמר", "אחר", "מאמר", "בשני", "יבמין", "ויבמה", "אחת"]) ∧
    (maamarAfterMaamar t w = true ↔ (t = true ∧ w = true)) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases w <;> decide

end Talmud.NothingAfterIntercourse
