import VerifiedTalmud.Catalog
/-! 86b:1. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.OilGradesEqual
open Catalog

def words : List String := ["גמ׳", "שוין", "והא", "אמרת", "ראשון", "למנורה", "והשאר", "למנחות", "אמר", "רב", "נחמן", "בר", "יצחק", "מאי", "שוין", "שוין", "למנחות:"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rav-nahman-b-yitzhak» then atWords ["רב", "נחמן", "בר", "יצחק"] else
  []

theorem objection :
    witness «rav-nahman-b-yitzhak» = [9] ∧
    atWords ["ראשון", "למנורה"] = [4] ∧
    atWords ["והשאר", "למנחות"] = [6] := by decide

theorem restriction :
    witness «rav-nahman-b-yitzhak» = [9] ∧
    atWords ["שוין"] = [1, 14, 15] ∧
    atWords ["מאי", "שוין", "שוין", "למנחות:"] = [13] := by decide

end Talmud.OilGradesEqual
