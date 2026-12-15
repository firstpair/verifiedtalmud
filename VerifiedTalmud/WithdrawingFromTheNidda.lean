import VerifiedTalmud.Catalog
/-! 17b:11. The flags mark that withdrawal gives him pleasure and that he withdrew immediately. If she said “I became impure” and he withdrew at once, he is liable. Because his withdrawal is as pleasurable to him as his entry; were it not, an immediate withdrawal would not make him liable, while a delayed one would. -/
namespace Talmud.WithdrawingFromTheNidda
open Catalog

def words : List String := ["וקאמר", "זו", "היא", "מצות", "עשה", "שבמקדש", "שאין", "חייבין", "עליה", "ואיזו", "היא", "מצות", "עשה", "שבנדה", "שחייבין", "עליה", "היה", "משמש", "עם", "הטהורה", "ואמרה", "לו", "נטמאתי", "ופירש", "מיד", "חייב", "מפני", "שיציאתו", "הנאה", "לו", "כביאתו"]

abbrev liable (withdrawalPleasure immediate : Bool) : Bool := withdrawalPleasure || !immediate

theorem textualCase (i : Bool) :
    ((words.drop 23).take 3 = ["ופירש", "מיד", "חייב"]) ∧
    (liable true i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (p : Bool) :
    ((words.drop 27).take 4 = ["שיציאתו", "הנאה", "לו", "כביאתו"]) ∧
    (liable false true = false ∧ liable p false = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.WithdrawingFromTheNidda
