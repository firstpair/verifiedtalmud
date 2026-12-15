import VerifiedTalmud.Catalog
/-! 81a:1. Represent the historical report as three textual associations. Group boils and sores together. Use the passage’s ranking for the argument about distress. Both head and clothes are ranked above the body without ranking them against each other. -/
namespace Talmud.LaundryAndTheWholeBodyInference
open Catalog

def words : List String := ["גוף", "כולו", "לא", "כל", "שכן", "אמרי", "אין", "כביסה", "אלימא", "לר'", "יוסי", "דאמר", "שמואל", "האי", "ערבוביתא", "דרישא", "מתיא", "לידי", "עוירא", "ערבוביתא", "דמאני", "מתיא", "לידי", "שעמומיתא", "ערבוביתא", "דגופא", "מתיא", "לידי", "שיחני", "וכיבי"]

inductive Site where | head | clothes | body deriving DecidableEq
inductive Effect where | blindness | derangement | sores deriving DecidableEq
abbrev reported : Site → Effect
  | .head => .blindness
  | .clothes => .derangement
  | .body => .sores
abbrev stronger (s : Site) := reported s != .sores

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 9).take 2 = ["לר'", "יוסי"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 11).take 2 = ["דאמר", "שמואל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 14).take 5 = ["ערבוביתא", "דרישא", "מתיא", "לידי", "עוירא"] ∧
     (words.drop 19).take 5 = ["ערבוביתא", "דמאני", "מתיא", "לידי", "שעמומיתא"] ∧
     (words.drop 24).take 6 = ["ערבוביתא", "דגופא", "מתיא", "לידי", "שיחני", "וכיבי"]) ∧
    (reported .head ≠ reported .clothes ∧ reported .clothes ≠ reported .body ∧ reported .head ≠ reported .body) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 5 = ["גוף", "כולו", "לא", "כל", "שכן"] ∧
     (words.drop 7).take 4 = ["כביסה", "אלימא", "לר'", "יוסי"]) ∧
    (stronger .clothes = true ∧ stronger .body = false ∧ stronger .head = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LaundryAndTheWholeBodyInference
