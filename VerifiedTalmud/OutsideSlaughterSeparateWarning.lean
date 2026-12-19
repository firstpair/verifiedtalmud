import VerifiedTalmud.Catalog
/-! 106a:14. Distinguish the penalty from the required warning for slaughter outside. The penalty clause alone leaves one premise missing. Fix the first clause. Support for both premises is now equivalent to the proposed use of the second verse, challenged immediately afterward. -/
namespace Talmud.OutsideSlaughterSeparateWarning
open Catalog

def words : List String := ["אלא", "שחיטה", "בשלמא", "עונש", "דכתיב", "(ויקרא", "יז,", "ד)", "ואל", "פתח", "אהל", "מועד", "לא", "הביאו", "אלא", "אזהרה", "מנלן", "אמר", "קרא", "(ויקרא", "יז,", "ז)", "ולא", "יזבחו", "עוד"]

def support (penalty warning : Bool) := penalty && warning

theorem textualCase  :
    ((words.drop 0).take 4 = ["אלא", "שחיטה", "בשלמא", "עונש"] ∧
     (words.drop 8).take 6 = ["ואל", "פתח", "אהל", "מועד", "לא", "הביאו"]) ∧
    (support true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (second : Bool) :
    ((words.drop 14).take 3 = ["אלא", "אזהרה", "מנלן"] ∧
     (words.drop 22).take 3 = ["ולא", "יזבחו", "עוד"]) ∧
    (support true second = true ↔ second = true) := by
  refine ⟨by decide, ?_⟩
  cases second <;> decide

end Talmud.OutsideSlaughterSeparateWarning
