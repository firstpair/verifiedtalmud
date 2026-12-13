import VerifiedTalmud.Catalog
/-! 3b:8. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.PassingThroughTown
open Catalog

def words : List String := ["אמר", "רבא", "דאמרי", "שר", "צבא", "בא", "לעיר", "ה\"ד", "אי", "דאתי", "וחליף", "ליעכב", "לא", "צריכא", "דאתי", "וקבע", "בג'", "מיהא", "לכנוס", "אספרווא", "דידיה", "בג'", "קאתו"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rava» then atWords ["אמר", "רבא"] else
  []

theorem premise :
    witness «rava» = [0] ∧
    atWords ["שר", "צבא", "בא", "לעיר"] = [3] ∧
    atWords ["אי", "דאתי", "וחליף", "ליעכב"] = [8] := by decide

theorem analysis :
    witness «rava» = [0] ∧
    atWords ["לא", "צריכא", "דאתי", "וקבע"] = [12] ∧
    atWords ["בג'", "מיהא", "לכנוס"] = [16] := by decide

end Talmud.PassingThroughTown
