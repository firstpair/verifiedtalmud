import VerifiedTalmud.Catalog
/-! 63a:3. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.ContrastingPurposes
open Catalog

def words : List String := ["והאמר", "רב", "חסדא", "פסח", "ששחטו", "בחוץ", "בשאר", "ימות", "השנה", "לשמו", "פטור", "שלא", "לשמו", "חייב"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rav-chisda» then atWords ["רב", "חסדא"] else
  []

theorem season :
    witness «rav-chisda» = [1] ∧
    atWords ["פסח", "ששחטו", "בחוץ"] = [3] ∧
    atWords ["בשאר", "ימות", "השנה"] = [6] := by decide

theorem purpose :
    witness «rav-chisda» = [1] ∧
    atWords ["לשמו"] = [9, 12] ∧
    atWords ["לשמו", "פטור"] = [9] ∧
    atWords ["שלא", "לשמו", "חייב"] = [11] := by decide

end Talmud.ContrastingPurposes
