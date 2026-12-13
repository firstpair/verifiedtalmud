import VerifiedTalmud.Catalog
/-! 102a:5. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.OvernightAndPresentation
open Catalog

def words : List String := ["אמר", "רב", "אשי", "אמריתה", "לשמעתא", "קמיה", "דרב", "נחמן", "אפילו", "תימא", "לן", "ממש", "ואפילו", "תימא", "דפיגל", "בזריקה"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rav-ashi» then atWords ["אמר", "רב", "אשי"] else
  if p = «rav-nachman-b-yaakov» then atWords ["קמיה", "דרב", "נחמן"] else
  []

theorem premise :
    witness «rav-ashi» = [0] ∧
    witness «rav-nachman-b-yaakov» = [5] ∧
    atWords ["אמריתה", "לשמעתא"] = [3] ∧
    atWords ["אפילו", "תימא", "לן", "ממש"] = [8] := by decide

theorem analysis :
    witness «rav-ashi» = [0] ∧
    witness «rav-nachman-b-yaakov» = [5] ∧
    atWords ["ואפילו", "תימא", "דפיגל", "בזריקה"] = [12] := by decide

end Talmud.OvernightAndPresentation
