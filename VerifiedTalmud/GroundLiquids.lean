import VerifiedTalmud.Catalog
/-! 17b:6. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.GroundLiquids
open Catalog

def words : List String := ["אמר", "רב", "פפא", "הא", "דאמרת", "בקרקע", "טהורין", "לא", "שנו", "אלא", "מים", "אבל", "דם", "לא"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rav-pappa» then atWords ["רב", "פפא"] else
  []

theorem water :
    witness «rav-pappa» = [1] ∧
    atWords ["בקרקע", "טהורין"] = [5] ∧
    atWords ["לא", "שנו", "אלא", "מים"] = [7] := by decide

theorem blood :
    witness «rav-pappa» = [1] ∧
    atWords ["אלא", "מים"] = [9] ∧
    atWords ["אבל", "דם", "לא"] = [11] := by decide

end Talmud.GroundLiquids
