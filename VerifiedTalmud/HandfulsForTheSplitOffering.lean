import VerifiedTalmud.Catalog
/-! 52a:21–22. Abba Yosei ben Dostai finds no half handful offered, so each half takes a whole one. The Rabbis find no tenth that needs two. The flags mark that the High Priest died and that a successor was appointed. -/
namespace Talmud.HandfulsForTheSplitOffering
open Catalog

def paragraph21 : List String := ["במאי", "קמיפלגי", "אבא", "יוסי", "בן", "דוסתאי", "סבר", "לא", "אשכחן", "חצי", "קומץ", "דקריב", "ורבנן", "סברי", "לא", "אשכחן", "עשרון", "דבעי", "שני", "קמצים"]
def paragraph22 : List String := ["בעי", "רבי", "יוחנן", "כהן", "גדול", "שמת", "ולא", "מינו", "אחר", "תחתיו"]

def words : List String := paragraph21 ++ paragraph22
abbrev handfuls (dostaiView : Bool) : Nat := if dostaiView then 2 else 1
abbrev vacancy (died appointed : Bool) := died && !appointed

def inPassage (p : Person) : Bool :=
  if p = «abba-yose-b-dostai» then decide ((words.drop 2).take 4 = ["אבא", "יוסי", "בן", "דוסתאי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 21).take 2 = ["רבי", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «abba-yose-b-dostai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 7).take 5 = ["לא", "אשכחן", "חצי", "קומץ", "דקריב"] ∧
     (words.drop 14).take 6 = ["לא", "אשכחן", "עשרון", "דבעי", "שני", "קמצים"]) ∧
    (handfuls true = 2 ∧ handfuls false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d a : Bool) :
    (inPassage «abba-yose-b-dostai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 23).take 7 = ["כהן", "גדול", "שמת", "ולא", "מינו", "אחר", "תחתיו"]) ∧
    (vacancy d a = true ↔ d = true ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases a <;> decide

end Talmud.HandfulsForTheSplitOffering
