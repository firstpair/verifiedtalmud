import VerifiedTalmud.Catalog
/-! 3b:2. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.BirdVowPossibility
open Catalog

def words : List String := ["ר'", "יוחנן", "אמר", "דכ\"ע", "לא", "מתפיס", "אלא", "היינו", "טעמא", "דר\"מ", "דחיישינן", "שמא", "צפורי", "נזיר", "טמא", "קיבל", "עליו"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rabbi-yochanan-b-napacha» then atWords ["יוחנן"] else
  if p = «rabbi-meir» then atWords ["דר\"מ"] else
  []

theorem common :
    witness «rabbi-yochanan-b-napacha» = [1] ∧
    witness «rabbi-meir» = [9] ∧
    atWords ["דכ\"ע", "לא", "מתפיס"] = [3] ∧
    atWords ["היינו", "טעמא", "דר\"מ"] = [7] := by decide

theorem possibility :
    witness «rabbi-yochanan-b-napacha» = [1] ∧
    witness «rabbi-meir» = [9] ∧
    atWords ["דחיישינן", "שמא"] = [10] ∧
    atWords ["צפורי", "נזיר", "טמא", "קיבל", "עליו"] = [12] := by decide

end Talmud.BirdVowPossibility
