import VerifiedTalmud.Catalog
/-! 84a:5–6. Model Rav Pappa’s stated observations. The edge flag denotes morning or evening and clear denotes sufficient vision at other times. Use apparent depth first and redness second. Compare the solar image with the white mark in the cited interpretation. -/
namespace Talmud.PappasSolarComparisonAndTheColorObjection
open Catalog

def paragraph5 : List String := ["שחמתית", "ונמצאת", "לבנה", "כו':", "אמר", "רב", "פפא", "מדקתני", "לבנה", "ש\"מ", "האי", "שמשא", "סומקתי", "היא", "תדע", "דקא", "סמקא", "צפרא", "ופניא", "והאי", "דלא", "קא", "חזינן", "כוליה", "יומא", "נהורין", "הוא", "דלא", "ברי"]
def paragraph6 : List String := ["מיתיבי", "(ויקרא", "יג,", "כה)", "ומראהו", "עמוק", "מן", "העור", "כמראה", "חמה", "עמוקה", "מן", "הצל", "והתם", "לבן", "הוא", "כמראה", "חמה", "ולא", "כמראה", "חמה", "כמראה", "חמה", "דעמוקה", "מן", "הצל", "ולא", "כמראה", "חמה", "דאילו", "התם", "לבן", "והכא", "אדום"]

def words : List String := paragraph5 ++ paragraph6
abbrev seesRed (edge clear : Bool) := edge || clear
abbrev appearance (sun : Bool) := (true,sun)

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 5).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase (e c : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 4).take 5 = ["אמר", "רב", "פפא", "מדקתני", "לבנה"] ∧
     (words.drop 15).take 4 = ["דקא", "סמקא", "צפרא", "ופניא"] ∧
     (words.drop 25).take 4 = ["נהורין", "הוא", "דלא", "ברי"]) ∧
    (seesRed e c = false ↔ e = false ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases c <;> decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 50).take 13 = ["כמראה", "חמה", "דעמוקה", "מן", "הצל", "ולא", "כמראה", "חמה", "דאילו", "התם", "לבן", "והכא", "אדום"]) ∧
    ((appearance true).1 = (appearance false).1 ∧ (appearance true).2 ≠ (appearance false).2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PappasSolarComparisonAndTheColorObjection
