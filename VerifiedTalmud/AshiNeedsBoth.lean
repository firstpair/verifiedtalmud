import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 71b:10. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.AshiNeedsBoth
open Catalog

def words : List String := ["אמר", "רב", "אשי", "אמריתה", "לשמעתיה", "קמיה", "דרב", "שימי", "ואצריכן", "דאי", "מהתם", "הוה", "אמינא", "הני", "מילי", "לגבוה", "אבל", "להדיוט", "אימא", "לא"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rav-ashi» then atWords ["רב", "אשי"] else
  if p = «rav-shimi-zevachim-71b» then atWords ["דרב", "שימי"] else
  []

theorem premise :
    witness «rav-ashi» = [1] ∧
    witness «rav-shimi-zevachim-71b» = [6] ∧
    atWords ["אמריתה", "לשמעתיה", "קמיה", "דרב", "שימי"] = [3] ∧
    atWords ["ואצריכן"] = [8] := by decide

theorem analysis :
    witness «rav-ashi» = [1] ∧
    witness «rav-shimi-zevachim-71b» = [6] ∧
    atWords ["דאי", "מהתם", "הוה", "אמינא"] = [9] ∧
    atWords ["הני", "מילי", "לגבוה", "אבל", "להדיוט", "אימא", "לא"] = [13] := by decide

end Talmud.AshiNeedsBoth
