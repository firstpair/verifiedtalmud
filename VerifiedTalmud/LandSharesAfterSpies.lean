import VerifiedTalmud.Catalog
/-! 117b:2. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.LandSharesAfterSpies
open Catalog

def words : List String := ["מרגלים", "יהושע", "וכלב", "נטלו", "חלקם", "מתלוננים", "ועדת", "קרח", "לא", "היה", "להם", "חלק", "בארץ", "הבנים", "נטלו", "בזכות", "אבי", "אביהן", "ובזכות", "אבי", "אמותיהן"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «joshua» then atWords ["יהושע"] else
  if p = «caleb» then atWords ["וכלב"] else
  if p = «korach» then atWords ["קרח"] else
  []

theorem premise :
    witness «joshua» = [1] ∧
    witness «caleb» = [2] ∧
    atWords ["מרגלים", "יהושע", "וכלב", "נטלו", "חלקם"] = [0] := by decide

theorem analysis :
    witness «korach» = [7] ∧
    atWords ["ועדת", "קרח", "לא", "היה", "להם", "חלק", "בארץ"] = [6] ∧
    atWords ["בזכות", "אבי", "אביהן", "ובזכות", "אבי", "אמותיהן"] = [15] := by decide

end Talmud.LandSharesAfterSpies
