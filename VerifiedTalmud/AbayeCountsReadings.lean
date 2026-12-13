import VerifiedTalmud.Catalog
/-! 94b:10. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.AbayeCountsReadings
open Catalog

def words : List String := ["בשלמא", "לאביי", "דאמר", "משמעות", "דורשין", "איכא", "בינייהו", "דר'", "ישמעאל", "סבר", "חדא", "כתיב", "ור'", "עקיבא", "סבר", "תרתי", "כתיב", "שפיר"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «abaye» then atWords ["לאביי"] else
  if p = «rabbi-yishmael-b-elisha» then atWords ["דר'", "ישמעאל"] else
  if p = «rabbi-akiva» then atWords ["ור'", "עקיבא"] else
  []

theorem premise :
    witness «abaye» = [1] ∧
    witness «rabbi-yishmael-b-elisha» = [7] ∧
    witness «rabbi-akiva» = [12] ∧
    atWords ["משמעות", "דורשין", "איכא", "בינייהו"] = [3] := by decide

theorem analysis :
    witness «abaye» = [1] ∧
    witness «rabbi-yishmael-b-elisha» = [7] ∧
    witness «rabbi-akiva» = [12] ∧
    atWords ["חדא", "כתיב"] = [10] ∧
    atWords ["תרתי", "כתיב"] = [15] := by decide

end Talmud.AbayeCountsReadings
