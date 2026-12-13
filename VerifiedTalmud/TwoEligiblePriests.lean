import VerifiedTalmud.Catalog
/-! 72a:11. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.TwoEligiblePriests
open Catalog

def words : List String := ["קתני", "מיהת", "משוך", "ונולד", "כשהוא", "מהול", "הרי", "אלו", "אוכלין", "תיובתא", "דרב", "הונא", "תיובתא"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rav-huna» then atWords ["דרב", "הונא"] else
  []

theorem premise :
    witness «rav-huna» = [10] ∧
    atWords ["משוך", "ונולד", "כשהוא", "מהול", "הרי", "אלו", "אוכלין"] = [2] := by decide

theorem analysis :
    witness «rav-huna» = [10] ∧
    atWords ["תיובתא"] = [9, 12] ∧
    atWords ["תיובתא", "דרב", "הונא", "תיובתא"] = [9] := by decide

end Talmud.TwoEligiblePriests
