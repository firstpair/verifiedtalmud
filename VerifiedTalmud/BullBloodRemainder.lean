import VerifiedTalmud.Catalog
/-! 25a:9. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.BullBloodRemainder
open Catalog

def words : List String := ["גופא", "אמר", "רב", "יהודה", "אמר", "רב", "השוחט", "צריך", "שיקבל", "את", "כל", "דמו", "של", "פר", "שנאמר", "(ויקרא", "ד,", "ז)", "ואת", "כל", "דם", "הפר", "ישפך", "והא", "בשיריים", "כתיב"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rav-yehudah-b-yechezkel» then atWords ["אמר", "רב", "יהודה"] else
  if p = «rav» then atWords ["אמר", "רב", "השוחט"] else
  []

theorem premise :
    witness «rav-yehudah-b-yechezkel» = [1] ∧
    witness «rav» = [4] ∧
    atWords ["שיקבל", "את", "כל", "דמו", "של", "פר"] = [8] := by decide

theorem analysis :
    witness «rav-yehudah-b-yechezkel» = [1] ∧
    witness «rav» = [4] ∧
    atWords ["ואת", "כל", "דם", "הפר", "ישפך"] = [18] ∧
    atWords ["והא", "בשיריים", "כתיב"] = [23] := by decide

end Talmud.BullBloodRemainder
