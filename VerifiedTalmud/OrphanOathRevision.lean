import VerifiedTalmud.Catalog
/-! 88a:6–8. Model the initial and corrected reports when a loan can be proved. The reports differ over denial of borrowing. -/
namespace Talmud.OrphanOathRevision
open Catalog

def words : List String := ["רבא", "אדרבה", "כל", "האומר", "לא", "לויתי", "כאומר", "לא", "פרעתי", "דמי"]

inductive Result where | barred | oath | collect deriving DecidableEq
def status (p : Person) (revised denied : Bool) : Result :=
  if p = «rav-yehudah-b-yechezkel» ∧ denied then (if revised then .collect else .barred) else .oath
theorem changed (d : Bool) : status «rav-yehudah-b-yechezkel» true d ≠ status «rav-yehudah-b-yechezkel» false d ↔ d = true := by
  cases d <;> decide
theorem oath (v d : Bool) : status «rav-yehudah-b-yechezkel» v d = .oath ↔ d = false := by
  cases v <;> cases d <;> decide
theorem reason : words.drop 2 = ["כל","האומר","לא","לויתי","כאומר","לא","פרעתי","דמי"] ∧
    (if words[0]? = some "רבא" then some «rava» else none) = some «rava» ∧ status «rav-yehudah-b-yechezkel» true true = .collect := by decide

end Talmud.OrphanOathRevision
