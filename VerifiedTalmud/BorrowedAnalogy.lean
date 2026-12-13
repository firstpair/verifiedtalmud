import VerifiedTalmud.Catalog
/-! 41a:4. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.BorrowedAnalogy
open Catalog

def words : List String := ["לפר", "זה", "פר", "העלם", "דבר", "של", "צבור", "הא", "בציבור", "גופיה", "כתיב", "אמר", "רב", "פפא", "משום", "דבעי", "אגמורי", "פר", "העלם", "דבר", "של", "צבור", "ביותרת", "ושתי", "כליות", "לשעירי", "עבודת", "כוכבים"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rav-pappa» then atWords ["רב", "פפא"] else
  []

theorem premise :
    witness «rav-pappa» = [12] ∧
    atWords ["פר", "העלם", "דבר", "של", "צבור"] = [2, 17] ∧
    atWords ["הא", "בציבור", "גופיה", "כתיב"] = [7] := by decide

theorem analysis :
    witness «rav-pappa» = [12] ∧
    atWords ["ביותרת", "ושתי", "כליות"] = [22] ∧
    atWords ["לשעירי", "עבודת", "כוכבים"] = [25] := by decide

end Talmud.BorrowedAnalogy
