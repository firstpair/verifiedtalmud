import VerifiedTalmud.Catalog
/-! 20b:4. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.WoodForWood
open Catalog

def words : List String := ["ואמר", "רבא", "לדברי", "רבי", "עצים", "טעונין", "קמיצה", "וא\"ר", "פפא", "לדברי", "רבי", "עצים", "צריכין", "עצים"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rava» then atWords ["רבא"] else
  if p = «rav-pappa» then atWords ["פפא"] else
  if p = «rabi» then atWords ["רבי"] else
  []

theorem portion :
    witness «rava» = [1] ∧
    witness «rabi» = [3, 10] ∧
    atWords ["לדברי", "רבי", "עצים"] = [2, 9] ∧
    atWords ["טעונין", "קמיצה"] = [5] := by decide

theorem fuel :
    witness «rav-pappa» = [8] ∧
    witness «rabi» = [3, 10] ∧
    atWords ["עצים"] = [4, 11, 13] ∧
    atWords ["עצים", "צריכין", "עצים"] = [11] := by decide

end Talmud.WoodForWood
