import VerifiedTalmud.Catalog
/-! 63a:14. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.CrowResemblance
open Catalog

def words : List String := ["ועורב", "הבא", "בראשי", "יונים", "אמר", "רב", "פפא", "לא", "תימא", "דאתי", "בריש", "יוני", "אלא", "דדמי", "רישיה", "לדיונה"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rav-pappa» then atWords ["רב", "פפא"] else
  []

theorem rejected :
    witness «rav-pappa» = [5] ∧
    atWords ["ועורב", "הבא", "בראשי", "יונים"] = [0] ∧
    atWords ["לא", "תימא", "דאתי", "בריש", "יוני"] = [7] := by decide

theorem comparison :
    witness «rav-pappa» = [5] ∧
    atWords ["בראשי", "יונים"] = [2] ∧
    atWords ["אלא", "דדמי", "רישיה", "לדיונה"] = [12] := by decide

end Talmud.CrowResemblance
