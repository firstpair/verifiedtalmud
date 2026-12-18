import VerifiedTalmud.Catalog
/-! 36b:8. Assume a false denial under oath. The first flag marks awareness of the debt and the second awareness of the offering, following the aligned explanation. Compare mistaken belief that nothing is owed with knowing denial. The model concerns the obligation alone, without valuing the offering. -/
namespace Talmud.KnowledgeOfTheDepositAndTheOath
open Catalog

def words : List String := ["וחייב", "על", "זדון", "השבועה", "ועל", "שגגתה", "עם", "זדון", "הפקדון", "ואינו", "חייב", "על", "שגגתה", "גרידתא", "ומה", "חייב", "על", "זדונה", "אשם", "בכסף", "שקלים"]

abbrev liable1975 (debt penalty : Bool) := (debt && penalty) || (debt && !penalty)

theorem textualCase (d : Bool) :
    ((words.drop 0).take 9 = ["וחייב", "על", "זדון", "השבועה", "ועל", "שגגתה", "עם", "זדון", "הפקדון"]) ∧
    (liable1975 d true = liable1975 d false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d p e q : Bool) :
    ((words.drop 9).take 12 = ["ואינו", "חייב", "על", "שגגתה", "גרידתא", "ומה", "חייב", "על", "זדונה", "אשם", "בכסף", "שקלים"]) ∧
    (liable1975 d p ≠ liable1975 e q ↔ d ≠ e) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases p <;> cases e <;> cases q <;> decide

end Talmud.KnowledgeOfTheDepositAndTheOath
