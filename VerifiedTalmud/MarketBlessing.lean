import VerifiedTalmud.Catalog
/-! 47b:3. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.MarketBlessing
open Catalog

def words : List String := ["מ\"מ", "כוס", "בעינן", "לימא", "מסייע", "ליה", "לר\"נ", "דאמר", "רב", "נחמן", "זמן", "אומרו", "אפילו", "בשוק", "דאי", "אמרת", "בעינן", "כוס", "כוס", "כל", "יומא", "מי", "איכא", "דלמא", "דאיקלע", "ליה", "כוס"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rav-nachman-b-yaakov» then atWords ["רב", "נחמן"] else
  []

theorem proposed :
    witness «rav-nachman-b-yaakov» = [8] ∧
    atWords ["לימא", "מסייע", "ליה"] = [3] ∧
    atWords ["זמן", "אומרו", "אפילו", "בשוק"] = [10] := by decide

theorem countercase :
    witness «rav-nachman-b-yaakov» = [8] ∧
    atWords ["כוס"] = [1, 17, 18, 26] ∧
    atWords ["דלמא", "דאיקלע", "ליה", "כוס"] = [23] := by decide

end Talmud.MarketBlessing
