import VerifiedTalmud.Catalog
/-! 103b:16. Use ordinary for all remaining meats in this clause, and fix milk as the cooking medium. Both enumerated exceptions are necessary. Compare this Mishnah’s table rule in the presence and absence of cheese, without resolving the later dispute over poultry. -/
namespace Talmud.SharedExceptionsForMeatAndCheese
open Catalog

def words : List String := ["מתני׳", "כל", "הבשר", "אסור", "לבשל", "בחלב", "חוץ", "מבשר", "דגים", "וחגבים", "ואסור", "להעלות", "עם", "הגבינה", "על", "השלחן", "חוץ", "מבשר", "דגים", "וחגבים"]

inductive Food where
  | ordinary | fish | locust
  deriving DecidableEq
def cooking (x : Food) := x != .fish && x != .locust
def tableRule (x : Food) (cheese : Bool) := cheese && x == .ordinary

theorem textualCase (x : Food) :
    ((words.drop 1).take 9 = ["כל", "הבשר", "אסור", "לבשל", "בחלב", "חוץ", "מבשר", "דגים", "וחגבים"]) ∧
    ((cooking x = true ↔ x = .ordinary) ∧ cooking .fish = cooking .locust) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (x : Food) :
    ((words.drop 10).take 10 = ["ואסור", "להעלות", "עם", "הגבינה", "על", "השלחן", "חוץ", "מבשר", "דגים", "וחגבים"]) ∧
    (tableRule x true = cooking x ∧ (tableRule x true ≠ tableRule x false ↔ x = .ordinary)) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.SharedExceptionsForMeatAndCheese
