import VerifiedTalmud.Catalog
/-! 86a:1. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.TodayAndTomorrow
open Catalog

def words : List String := ["לאפוקי", "מדבעא", "מיניה", "רבא", "מרב", "נחמן", "דאמר", "היום", "אי", "את", "אשתי", "ולמחר", "את", "אשתי:"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rava» then atWords ["רבא"] else
  if p = «rav-nachman-b-yaakov» then atWords ["מרב", "נחמן"] else
  []

theorem firstDay :
    witness «rava» = [3] ∧
    witness «rav-nachman-b-yaakov» = [4] ∧
    atWords ["מדבעא", "מיניה", "רבא", "מרב", "נחמן"] = [1] ∧
    atWords ["היום", "אי", "את", "אשתי"] = [7] := by decide

theorem secondDay :
    witness «rava» = [3] ∧
    witness «rav-nachman-b-yaakov» = [4] ∧
    atWords ["אי", "את", "אשתי"] = [8] ∧
    atWords ["ולמחר", "את", "אשתי:"] = [11] := by decide

end Talmud.TodayAndTomorrow
