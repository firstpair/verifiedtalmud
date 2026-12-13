import VerifiedTalmud.Catalog
/-! 43a:4. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.SellerCreditorInterest
open Catalog

def words : List String := ["דאמר", "רבין", "בר", "שמואל", "משמיה", "דשמואל", "המוכר", "שדה", "לחבירו", "שלא", "באחריות", "אין", "מעיד", "לו", "עליה", "מפני", "שמעמידה", "בפני", "בעל", "חובו"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «shmuel-(amora)» then atWords ["משמיה", "דשמואל"] else
  []

theorem premise :
    witness «shmuel-(amora)» = [4] ∧
    atWords ["המוכר", "שדה", "לחבירו", "שלא", "באחריות"] = [6] ∧
    atWords ["אין", "מעיד", "לו", "עליה"] = [11] := by decide

theorem analysis :
    witness «shmuel-(amora)» = [4] ∧
    atWords ["מפני", "שמעמידה", "בפני", "בעל", "חובו"] = [15] := by decide

end Talmud.SellerCreditorInterest
