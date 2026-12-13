import VerifiedTalmud.Catalog
/-! 44b:12. Rabbi Shimon’s two proposals given insufficient means for the full set of bulls and libations. -/
namespace Talmud.LibationsPriority
open Catalog

def words : List String := ["מתני׳", "הפרים", "והאילים", "והכבשים", "(והשעירים)", "אינן", "מעכבין", "זה", "את", "זה", "ר'", "שמעון", "[אומר]", "אם", "היו", "להם", "פרים", "מרובים", "ולא", "היו", "להם", "נסכים", "יביא", "פר", "אחד", "ונסכים", "ולא", "יקריבו", "כולם", "בלא", "נסכים:"]

def named (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 11).take 1 = ["שמעון"]) else
  false
def recommended (one withLibations : Bool) := one && withLibations

theorem comparison :
    named «shimon-bar-yochai» = true ∧
    (words.drop 22).take 4 = ["יביא", "פר", "אחד", "ונסכים"] ∧
    (words.drop 26).take 5 = ["ולא", "יקריבו", "כולם", "בלא", "נסכים:"] ∧
    (recommended true true = true ∧ recommended false false = false) := by
  decide

theorem necessity (b l : Bool) :
    named «shimon-bar-yochai» = true ∧
    (words.drop 13).take 9 = ["אם", "היו", "להם", "פרים", "מרובים", "ולא", "היו", "להם", "נסכים"] ∧
    (recommended b l = true → l = true) := by
  cases b <;> cases l <;> decide

end Talmud.LibationsPriority
