import VerifiedTalmud.Catalog
/-! 44b:18. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.SaleAndRelease
open Catalog

def words : List String := ["אמר", "רב", "יוסף", "ניחזי", "אנן", "מדתני", "בברייתא", "המוכר", "עבדו", "לחו\"ל", "יצא", "לחירות", "וצריך", "גט", "שחרור", "מרבו", "שני", "שמע", "מינה", "קנייה", "רבו", "שני", "ולא", "הדרי", "זביני", "וכי", "אמר", "שמואל", "התם", "אינה", "מכורה", "ומעות", "חוזרין"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rav-yosef-b-chiyya» then atWords ["רב", "יוסף"] else
  if p = «shmuel-(amora)» then atWords ["שמואל"] else
  []

theorem document :
    witness «rav-yosef-b-chiyya» = [1] ∧
    atWords ["וצריך", "גט", "שחרור", "מרבו", "שני"] = [12] ∧
    atWords ["קנייה", "רבו", "שני"] = [19] := by decide

theorem refund :
    witness «rav-yosef-b-chiyya» = [1] ∧
    witness «shmuel-(amora)» = [27] ∧
    atWords ["ולא", "הדרי", "זביני"] = [22] ∧
    atWords ["אינה", "מכורה", "ומעות", "חוזרין"] = [29] := by decide

end Talmud.SaleAndRelease
