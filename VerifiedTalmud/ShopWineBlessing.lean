import VerifiedTalmud.Catalog
/-! 95b:12. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.ShopWineBlessing
open Catalog

def words : List String := ["אמר", "רב", "יהודה", "יין", "הנמכר", "בחנות", "מברכין", "עליו", "בורא", "פרי", "הגפן", "ורב", "חסדא", "אמר", "גבי", "חמרא", "דאקרים", "למה", "לי"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rav-yehudah-b-yechezkel» then atWords ["רב", "יהודה"] else
  if p = «rav-chisda» then atWords ["ורב", "חסדא"] else
  []

theorem blessing :
    witness «rav-yehudah-b-yechezkel» = [1] ∧
    atWords ["יין", "הנמכר", "בחנות"] = [3] ∧
    atWords ["בורא", "פרי", "הגפן"] = [8] := by decide

theorem response :
    witness «rav-yehudah-b-yechezkel» = [1] ∧
    witness «rav-chisda» = [11] ∧
    atWords ["ורב", "חסדא", "אמר"] = [11] ∧
    atWords ["חמרא", "דאקרים", "למה", "לי"] = [15] := by decide

end Talmud.ShopWineBlessing
