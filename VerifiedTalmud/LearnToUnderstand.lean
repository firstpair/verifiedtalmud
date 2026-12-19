import VerifiedTalmud.Catalog
/-! 68a:12. The flag says whether to do. Permitted. -/
namespace Talmud.LearnToUnderstand
open Catalog

def words : List String := ["היכי", "עביד", "הכי", "והאנן", "תנן", "העושה", "מעשה", "חייב", "להתלמד", "שאני", "דאמר", "מר", "(דברים", "יח,", "ט)", "לא", "תלמד", "לעשות", "לעשות", "אי", "אתה", "למד", "אבל", "אתה", "למד", "להבין", "ולהורות:"]

abbrev mayLearn4464 (toDo : Bool) : Bool := !toDo

theorem textualCase  :
    ((words.drop 15).take 3 = ["לא", "תלמד", "לעשות"]) ∧
    (mayLearn4464 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 22).take 5 = ["אבל", "אתה", "למד", "להבין", "ולהורות:"]) ∧
    (mayLearn4464 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LearnToUnderstand
