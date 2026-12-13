import VerifiedTalmud.Catalog
/-! 41a:5. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.IntentToDistress
open Catalog

def words : List String := ["ורב", "נחמן", "ורב", "עמרם", "ורב", "יצחק", "אמרי", "אפי'", "למ\"ד", "אדם", "אוסר", "דבר", "שאינו", "שלו", "ה\"מ", "כותי", "אבל", "ישראל", "לצעוריה", "קא", "מיכוין"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rav-nachman-b-yaakov» then atWords ["ורב", "נחמן"] else
  if p = «rav-amram» then atWords ["ורב", "עמרם"] else
  []

theorem premise :
    witness «rav-nachman-b-yaakov» = [0] ∧
    witness «rav-amram» = [2] ∧
    atWords ["ורב", "יצחק", "אמרי"] = [4] ∧
    atWords ["אפי'", "למ\"ד", "אדם", "אוסר", "דבר", "שאינו", "שלו"] = [7] := by decide

theorem analysis :
    witness «rav-nachman-b-yaakov» = [0] ∧
    witness «rav-amram» = [2] ∧
    atWords ["אבל", "ישראל", "לצעוריה", "קא", "מיכוין"] = [16] := by decide

end Talmud.IntentToDistress
