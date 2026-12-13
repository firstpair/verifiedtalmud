import VerifiedTalmud.Catalog
/-! 134a:15. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.TwoPresumptions
open Catalog

def words : List String := ["אמר", "רבא", "הכא", "פרה", "בחזקת", "פטורה", "קיימא", "קמה", "בחזקת", "חיובא", "קיימא"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rava» then atWords ["רבא"] else
  []

theorem presumptions :
    witness «rava» = [1] ∧
    atWords ["בחזקת"] = [4, 8] ∧
    atWords ["קיימא"] = [6, 10] := by decide

theorem contrast :
    witness «rava» = [1] ∧
    atWords ["פרה", "בחזקת", "פטורה"] = [3] ∧
    atWords ["קמה", "בחזקת", "חיובא"] = [7] := by decide

end Talmud.TwoPresumptions
