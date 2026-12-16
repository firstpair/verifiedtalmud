import VerifiedTalmud.Catalog
/-! 40b:5. The premise for resistance to sin combines Scripture, Mishna and proper conduct. The conclusion describes resistance to quick failure, without claiming immunity. A mixed pattern satisfies neither the threefold premise nor the complete absence specified in the final clause. -/
namespace Talmud.TheThreefoldCordAndItsTwoExtremes
open Catalog

def words : List String := ["מתני׳", "כל", "שישנו", "במקרא", "ובמשנה", "ובדרך", "ארץ", "לא", "במהרה", "הוא", "חוטא", "שנאמר", "(קהלת", "ד,", "יב)", "והחוט", "המשולש", "לא", "במהרה", "ינתק", "וכל", "שאינו", "לא", "במקרא", "ולא", "במשנה", "ולא", "בדרך", "ארץ", "אינו", "מן", "היישוב"]

abbrev cord175 (scripture mishna conduct : Bool) := scripture && mishna && conduct
abbrev absent175 (scripture mishna conduct : Bool) := !scripture && !mishna && !conduct

theorem textualCase (s m c : Bool) :
    ((words.drop 1).take 10 = ["כל", "שישנו", "במקרא", "ובמשנה", "ובדרך", "ארץ", "לא", "במהרה", "הוא", "חוטא"] ∧
     (words.drop 15).take 5 = ["והחוט", "המשולש", "לא", "במהרה", "ינתק"]) ∧
    (cord175 s m c = true ↔ s = true ∧ m = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases m <;> cases c <;> decide

theorem consequence (s m c : Bool) :
    ((words.drop 20).take 12 = ["וכל", "שאינו", "לא", "במקרא", "ולא", "במשנה", "ולא", "בדרך", "ארץ", "אינו", "מן", "היישוב"]) ∧
    ((cord175 s m c = false ∧ absent175 s m c = false) ↔ s ≠ m ∨ m ≠ c) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases m <;> cases c <;> decide

end Talmud.TheThreefoldCordAndItsTwoExtremes
