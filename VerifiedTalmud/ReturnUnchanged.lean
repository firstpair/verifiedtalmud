import VerifiedTalmud.Catalog
/-! 53b:3. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.ReturnUnchanged
open Catalog

def words : List String := ["מתיב", "רב", "פפא", "גזל", "מטבע", "ונפסל", "תרומה", "ונטמאת", "חמץ", "ועבר", "עליו", "הפסח", "אומר", "לו", "הרי", "שלך", "לפניך"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rav-pappa» then atWords ["רב", "פפא"] else
  []

theorem objects :
    witness «rav-pappa» = [1] ∧
    atWords ["גזל", "מטבע", "ונפסל"] = [3] ∧
    atWords ["תרומה", "ונטמאת"] = [6] ∧
    atWords ["חמץ", "ועבר", "עליו", "הפסח"] = [8] := by decide

theorem response :
    witness «rav-pappa» = [1] ∧
    atWords ["אומר", "לו"] = [12] ∧
    atWords ["הרי", "שלך", "לפניך"] = [14] := by decide

end Talmud.ReturnUnchanged
