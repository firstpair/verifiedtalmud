import VerifiedTalmud.Catalog
/-! 110a:5. The first flag marks intercourse after she came of age, the second that she was seated on the bridal chair, the third the reading of the Neresh incident. On Rav’s statement only intercourse confirms the first marriage. Rav Berona and Rav Ḥananel did not require a bill of divorce from the man who snatched her, so the bridal chair confirmed the first marriage. -/
namespace Talmud.ChuppahInNeresh
open Catalog

def words : List String := ["ומי", "אמר", "רב", "כי", "בעל", "אין", "אי", "לא", "בעל", "לא", "והא", "ההיא", "עובדא", "דהוה", "בנרש", "ואיקדישה", "כשהיא", "קטנה", "וגדלה", "ואותביה", "אבי", "כורסייא", "ואתא", "אחרינא", "וחטפה", "מיניה", "ורב", "ברונא", "ורב", "חננאל", "תלמידי", "דרב", "הוו", "התם", "ולא", "הצריכוה", "גיטא", "מבתרא"]

abbrev firstValid (intercourse chuppah byIncident : Bool) := intercourse || (chuppah && byIncident)

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 3 = ["ומי", "אמר", "רב"]) else
  if p = «rav-berona» then decide ((words.drop 26).take 2 = ["ורב", "ברונא"]) else
  if p = «rav-chananel» then decide ((words.drop 28).take 2 = ["ורב", "חננאל"]) else
  false

theorem textualCase (i c : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-berona» = true ∧
     inPassage «rav-chananel» = true ∧
     (words.drop 3).take 7 = ["כי", "בעל", "אין", "אי", "לא", "בעל", "לא"]) ∧
    (firstValid i c false = i) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases c <;> decide

theorem consequence  :
    (inPassage «rav» = true ∧
     inPassage «rav-berona» = true ∧
     inPassage «rav-chananel» = true ∧
     (words.drop 34).take 4 = ["ולא", "הצריכוה", "גיטא", "מבתרא"]) ∧
    (firstValid false true true = true ∧ firstValid false false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ChuppahInNeresh
