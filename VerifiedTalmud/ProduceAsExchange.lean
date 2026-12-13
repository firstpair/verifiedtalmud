import VerifiedTalmud.Catalog
/-! 28b:3. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.ProduceAsExchange
open Catalog

def words : List String := ["הניחא", "לרב", "ששת", "דאמר", "פירות", "עבדי", "חליפין", "אלא", "לר\"נ", "דאמר", "פירות", "לא", "עבדי", "חליפין", "מאי", "איכא", "למימר"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rav-sheshet» then atWords ["לרב", "ששת"] else
  if p = «rav-nachman-b-yaakov» then atWords ["לר\"נ"] else
  []

theorem contrast :
    witness «rav-sheshet» = [1] ∧
    witness «rav-nachman-b-yaakov» = [8] ∧
    atWords ["פירות", "עבדי", "חליפין"] = [4] ∧
    atWords ["פירות", "לא", "עבדי", "חליפין"] = [10] := by decide

theorem problem :
    witness «rav-sheshet» = [1] ∧
    witness «rav-nachman-b-yaakov» = [8] ∧
    atWords ["הניחא", "לרב", "ששת"] = [0] ∧
    atWords ["אלא", "לר\"נ"] = [7] ∧
    atWords ["מאי", "איכא", "למימר"] = [14] := by decide

end Talmud.ProduceAsExchange
