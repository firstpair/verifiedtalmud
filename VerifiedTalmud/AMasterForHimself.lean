import VerifiedTalmud.Catalog
/-! 22a:10. The flags mark the master’s fine bread and the slave’s coarse bread. “He fares well with you” forbids that difference. Three are named: food, drink and bedding. So one who acquires a Hebrew slave acquires a master for himself. -/
namespace Talmud.AMasterForHimself
open Catalog

def words : List String := ["ת\"ר", "כי", "טוב", "לו", "עמך", "עמך", "במאכל", "עמך", "במשתה", "שלא", "תהא", "אתה", "אוכל", "פת", "נקיה", "והוא", "אוכל", "פת", "קיבר", "אתה", "שותה", "יין", "ישן", "והוא", "שותה", "יין", "חדש", "אתה", "ישן", "על", "גבי", "מוכין", "והוא", "ישן", "על", "גבי", "תבן", "מכאן", "אמרו", "כל", "הקונה", "עבד", "עברי", "כקונה", "אדון", "לעצמו"]

abbrev equalTreatment (masterFine slaveCoarse : Bool) := !(masterFine && slaveCoarse)
abbrev needs (food drink bedding : Nat) : Nat := food + drink + bedding

theorem textualCase (s : Bool) :
    ((words.drop 9).take 10 = ["שלא", "תהא", "אתה", "אוכל", "פת", "נקיה", "והוא", "אוכל", "פת", "קיבר"]) ∧
    (equalTreatment true true = false ∧ equalTreatment false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (n : Nat) :
    ((words.drop 39).take 7 = ["כל", "הקונה", "עבד", "עברי", "כקונה", "אדון", "לעצמו"]) ∧
    (needs 1 1 1 = 3 ∧ needs 1 1 n = 2 + n) := by
  refine ⟨by decide, ?_⟩
  unfold needs
  omega

end Talmud.AMasterForHimself
