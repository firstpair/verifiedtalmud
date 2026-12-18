import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 84b:9. The preceding account identifies the first-person witness as Rabbi Elazar ben Shimon’s wife. Her husband speaks in the dream. The narrative links a localized sign to a particular omission. Hold hearing the insult fixed. The standard in the dream is protesting adequately, leaving open whether any lesser protest occurred. -/
namespace Talmud.TheEarAndTheNeglectedProtest
open Catalog

def words : List String := ["כי", "הוה", "סליקנא", "מעיננא", "ליה", "במזייה", "כי", "הוה", "משתמטא", "ביניתא", "מיניה", "הוה", "אתי", "דמא", "יומא", "חד", "חזאי", "ריחשא", "דקא", "נפיק", "מאוניה", "חלש", "דעתאי", "איתחזי", "לי", "בחלמא", "אמר", "לי", "לא", "מידי", "הוא", "יומא", "חד", "שמעי", "בזילותא", "דצורבא", "מרבנן", "ולא", "מחאי", "כדבעי", "לי"]

abbrev omission1355 (heard adequate : Bool) := heard = true ∧ adequate = false
abbrev explanation1355 (localized omission : Bool) := localized && omission

def inPassage (p : Person) : Bool :=
  if p = «wife-of-elazar-ben-shimon» then decide ((words.drop 16).take 1 = ["חזאי"]) else
  if p = «rabbi-elazar-b-shimon» then decide ((words.drop 26).take 2 = ["אמר", "לי"]) else
  false

theorem textualCase  :
    (inPassage «wife-of-elazar-ben-shimon» = true ∧
     inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 14).take 7 = ["יומא", "חד", "חזאי", "ריחשא", "דקא", "נפיק", "מאוניה"] ∧
     (words.drop 23).take 3 = ["איתחזי", "לי", "בחלמא"]) ∧
    («wife-of-elazar-ben-shimon» ≠ «rabbi-elazar-b-shimon» ∧ explanation1355 true true = true ∧ explanation1355 true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (adequate : Bool) :
    (inPassage «wife-of-elazar-ben-shimon» = true ∧
     inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 31).take 10 = ["יומא", "חד", "שמעי", "בזילותא", "דצורבא", "מרבנן", "ולא", "מחאי", "כדבעי", "לי"]) ∧
    (omission1355 true adequate ↔ adequate = false) := by
  refine ⟨by decide, ?_⟩
  cases adequate <;> decide

end Talmud.TheEarAndTheNeglectedProtest
