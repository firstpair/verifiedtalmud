import VerifiedTalmud.Catalog
/-! 118b:9–10. Each worker becomes liable once the stones are delivered to him: the chiseler, then the donkey driver, the porter, the builder and the architect. The first flag is that he is the last in the chain; the second that the work is by contract. Here the workers are hired, there they work by contract, and then only the last is liable. -/
namespace Talmud.ChainOfStoneWorkers
open Catalog

def paragraph9 : List String := ["ת\"ר", "החצב", "שמסר", "לסתת", "הסתת", "חייב", "הסתת", "שמסר", "לחמר", "החמר", "חייב", "החמר", "שמסר", "לכתף", "הכתף", "חייב", "הכתף", "שמסר", "לבנאי", "הבנאי", "חייב", "הבנאי", "שמסר", "לאדריכל", "אדריכל", "חייב", "ואם", "הניח", "אבן", "על", "הדימוס", "והזיקה", "כולן", "חייבין", "לשלם"]
def paragraph10 : List String := ["והתניא", "אחרון", "חייב", "וכולן", "פטורים", "לא", "קשיא", "כאן", "בשכירות", "כאן", "בקבלנות:"]

def words : List String := paragraph9 ++ paragraph10
abbrev liableHolder (isLast byContract : Bool) : Bool := isLast || !byContract

theorem textualCase (l : Bool) :
    ((words.drop 6).take 5 = ["הסתת", "שמסר", "לחמר", "החמר", "חייב"]) ∧
    (liableHolder l false = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (c : Bool) :
    ((words.drop 36).take 4 = ["אחרון", "חייב", "וכולן", "פטורים"]) ∧
    (liableHolder false true = false ∧ liableHolder true c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.ChainOfStoneWorkers
