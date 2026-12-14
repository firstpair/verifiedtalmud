import VerifiedTalmud.Catalog
/-! 95b:7–8. The flags mark remarriage by the court’s permission and that she must leave. By the court she leaves but is exempt from an offering; by witnesses alone she is liable. By witnesses, the brother-in-law’s wife remains permitted to her husband; by the court she is prohibited, while his own wife stays permitted. -/
namespace Talmud.PowerOfTheCourt
open Catalog

def paragraph7 : List String := ["א\"ר", "אמי", "ארישא", "ניסת", "ע\"פ", "ב\"ד", "תצא", "ופטורה", "מן", "הקרבן", "על", "פי", "עדים", "תצא", "וחייבת", "בקרבן", "יפה", "כחו", "של", "ב\"ד", "שפטרה", "מן", "הקרבן"]
def paragraph8 : List String := ["וקאמר", "ת\"ק", "ל\"ש", "על", "פי", "עדים", "דאשת", "גיסו", "שריא", "ול\"ש", "ע\"פ", "בית", "דין", "דאשת", "גיסו", "אסירא"]

def words : List String := paragraph7 ++ paragraph8
abbrev offering (byCourt mustLeave : Bool) : Bool := mustLeave && !byCourt
abbrev permittedToHusband (byCourt brotherInLawsWife : Bool) : Bool := !(byCourt && brotherInLawsWife)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 0).take 2 = ["א\"ר", "אמי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-ammi» = true ∧
     (words.drop 16).take 3 = ["יפה", "כחו", "של"]) ∧
    (offering true true = false ∧ offering false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-ammi» = true ∧
     (words.drop 29).take 3 = ["דאשת", "גיסו", "שריא"]) ∧
    (permittedToHusband false true = true ∧ permittedToHusband true true = false ∧ permittedToHusband true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PowerOfTheCourt
