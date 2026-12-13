import VerifiedTalmud.Catalog
/-! 109b:9. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.IncenseCommunity
open Catalog

def words : List String := ["א\"ר", "זירא", "אמר", "רב", "חסדא", "אמר", "רב", "ירמיה", "בר", "אבא", "אמר", "רב", "מאי", "פטור", "פטור", "ציבור"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rav-zera» then atWords ["זירא"] else
  if p = «rav-chisda» then atWords ["רב", "חסדא"] else
  if p = «rav-yirmeyah-b-abba» then atWords ["רב", "ירמיה", "בר", "אבא"] else
  if p = «rav» then atWords ["אמר", "רב", "מאי"] else
  []

theorem chain :
    witness «rav-zera» = [1] ∧
    witness «rav-chisda» = [3] ∧
    witness «rav-yirmeyah-b-abba» = [6] ∧
    witness «rav» = [10] ∧
    atWords ["אמר", "רב"] = [2, 5, 10] := by decide

theorem subject :
    witness «rav-zera» = [1] ∧
    witness «rav-chisda» = [3] ∧
    witness «rav-yirmeyah-b-abba» = [6] ∧
    witness «rav» = [10] ∧
    atWords ["פטור"] = [13, 14] ∧
    atWords ["פטור", "ציבור"] = [14] := by decide

end Talmud.IncenseCommunity
