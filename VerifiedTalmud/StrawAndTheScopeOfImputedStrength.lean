import VerifiedTalmud.Catalog
/-! 14a:14–15. A beam already strong or comparable to a strong beam of its kind passes either reading of imputed strength. The new case lacks actual strength and a strong model of the same material. Other requirements are held fixed. -/
namespace Talmud.StrawAndTheScopeOfImputedStrength
open Catalog

def paragraph14 : List String := ["היתה", "של", "קש", "כו':", "מאי", "קמ\"ל", "דאמרינן", "רואין", "היינו", "הך"]
def paragraph15 : List String := ["מהו", "דתימא", "במינה", "אמרינן", "שלא", "במינה", "לא", "אמרינן", "קמ\"ל:"]

def words : List String := paragraph14 ++ paragraph15
abbrev credited (broad sameKind strong : Bool) := strong || sameKind || broad

theorem textualCase (s : Bool) :
    ((words.drop 0).take 4 = ["היתה", "של", "קש", "כו':"] ∧
     (words.drop 4).take 6 = ["מאי", "קמ\"ל", "דאמרינן", "רואין", "היינו", "הך"]) ∧
    (credited false true s = credited true true s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (k s : Bool) :
    ((words.drop 10).take 9 = ["מהו", "דתימא", "במינה", "אמרינן", "שלא", "במינה", "לא", "אמרינן", "קמ\"ל:"]) ∧
    (credited true k s ≠ credited false k s ↔ k = false ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases s <;> decide

end Talmud.StrawAndTheScopeOfImputedStrength
