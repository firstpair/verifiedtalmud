import VerifiedTalmud.Catalog
/-! 34a:3. In textual order the first three pairs represent matza, festival rejoicing and assembly. Each pair records timing and obligation for women as stated here. The other three examples are Torah study, procreation and redemption of the son. All six examples contradict an exceptionless prediction from timing alone. -/
namespace Talmud.CounterexamplesToTheTimeCriterion
open Catalog

def words : List String := ["וכללא", "הוא", "הרי", "מצה", "שמחה", "הקהל", "דמצות", "עשה", "שהזמן", "גרמא", "ונשים", "חייבות", "ותו", "והרי", "תלמוד", "תורה", "פריה", "ורביה", "ופדיון", "הבן", "דלאו", "מצות", "עשה", "שהזמן", "גרמא", "הוא", "ונשים", "פטורות"]

abbrev predicts127 (timed : Bool) := !timed
abbrev cases127 := [(true,true),(true,true),(true,true),(false,false),(false,false),(false,false)]

theorem textualCase  :
    ((words.drop 2).take 10 = ["הרי", "מצה", "שמחה", "הקהל", "דמצות", "עשה", "שהזמן", "גרמא", "ונשים", "חייבות"]) ∧
    ((cases127.take 3).all (fun p => p.1 && p.2) = true ∧ predicts127 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 7 = ["והרי", "תלמוד", "תורה", "פריה", "ורביה", "ופדיון", "הבן"] ∧
     (words.drop 26).take 2 = ["ונשים", "פטורות"]) ∧
    (cases127.length = 6 ∧ (cases127.filter fun p => predicts127 p.1 == p.2) = []) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CounterexamplesToTheTimeCriterion
