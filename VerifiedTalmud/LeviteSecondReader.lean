import VerifiedTalmud.Catalog
/-! 25b:4. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.LeviteSecondReader
open Catalog

def words : List String := ["ההוא", "דאתא", "לקמיה", "דרבי", "יהושע", "בן", "לוי", "אמר", "ליה", "מוחזקני", "בזה", "שהוא", "לוי", "אמר", "ליה", "מה", "ראית", "אמר", "ליה", "שקרא", "שני", "בבית", "הכנסת", "בחזקת", "שהוא", "לוי", "או", "בחזקת", "שהוא", "גדול", "שקרא", "לפניו", "כהן", "והעלהו", "רבי", "יהושע", "בן", "לוי", "ללויה", "על", "פיו"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rabbi-yehoshua-b-levi» then atWords ["רבי", "יהושע", "בן", "לוי"] else
  []

theorem premise :
    witness «rabbi-yehoshua-b-levi» = [34] ∧
    atWords ["שקרא", "שני", "בבית", "הכנסת"] = [19] ∧
    atWords ["בחזקת", "שהוא", "לוי", "או", "בחזקת", "שהוא", "גדול"] = [23] := by decide

theorem analysis :
    witness «rabbi-yehoshua-b-levi» = [34] ∧
    atWords ["שקרא", "לפניו", "כהן"] = [30] ∧
    atWords ["והעלהו", "רבי", "יהושע", "בן", "לוי", "ללויה", "על", "פיו"] = [33] := by decide

end Talmud.LeviteSecondReader
