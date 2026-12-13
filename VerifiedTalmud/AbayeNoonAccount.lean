import VerifiedTalmud.Catalog
/-! 31b:3. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.AbayeNoonAccount
open Catalog

def words : List String := ["אביי", "אמר", "לא", "קס\"ד", "דקאים", "בצפרא", "אלא", "הכא", "במאי", "עסקינן", "דקאים", "בטיהרא", "ואמר", "שור", "שחור", "שיצא", "מביתי", "ראשון", "ליהוי", "הקדש", "ואמרו", "ליה", "לבן", "נפק", "ואמר", "להון", "אי", "הוה", "ידענא", "דלבן", "נפק", "לא", "אמרי", "שחור"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «abaye» then atWords ["אביי", "אמר"] else
  []

theorem premise :
    witness «abaye» = [0] ∧
    atWords ["דקאים", "בצפרא"] = [4] ∧
    atWords ["דקאים", "בטיהרא"] = [10] := by decide

theorem analysis :
    witness «abaye» = [0] ∧
    atWords ["שור", "שחור"] = [13] ∧
    atWords ["לבן", "נפק"] = [22] ∧
    atWords ["אי", "הוה", "ידענא", "דלבן", "נפק", "לא", "אמרי", "שחור"] = [26] := by decide

end Talmud.AbayeNoonAccount
