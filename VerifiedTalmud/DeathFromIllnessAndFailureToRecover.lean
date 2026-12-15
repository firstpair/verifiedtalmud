import VerifiedTalmud.Catalog
/-! 73a:7–9. Keep collapse and snakebite in that order. Encode the two rulings in the baraita without supplying a solution to the ensuing question. Append the separately transmitted lion case under the nonrecovery formulation in the aligned edition. -/
namespace Talmud.DeathFromIllnessAndFailureToRecover
open Catalog

def paragraph7 : List String := ["ת\"ר", "זה", "גיטיך", "מהיום", "אם", "מתי", "מחולי", "זה", "ונפל", "הבית", "עליו", "או", "הכישו", "נחש", "אינו", "גט", "אם", "לא", "אעמוד", "מחולי", "זה", "ונפל", "עליו", "בית", "או", "הכישו", "נחש", "ה\"ז", "גט"]
def paragraph8 : List String := ["מאי", "שנא", "רישא", "ומאי", "שנא", "סיפא"]
def paragraph9 : List String := ["שלחו", "מתם", "אכלו", "ארי", "אין", "לנו"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev initialCases (causeClause : Bool) := if causeClause then [false,false] else [true,true]
abbrev reportedCases := initialCases false ++ [false]

theorem textualCase  :
    ((words.drop 4).take 12 = ["אם", "מתי", "מחולי", "זה", "ונפל", "הבית", "עליו", "או", "הכישו", "נחש", "אינו", "גט"] ∧
     (words.drop 16).take 13 = ["אם", "לא", "אעמוד", "מחולי", "זה", "ונפל", "עליו", "בית", "או", "הכישו", "נחש", "ה\"ז", "גט"]) ∧
    (List.zip (initialCases true) (initialCases false) = [(false,true),(false,true)]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 29).take 6 = ["מאי", "שנא", "רישא", "ומאי", "שנא", "סיפא"] ∧
     (words.drop 35).take 6 = ["שלחו", "מתם", "אכלו", "ארי", "אין", "לנו"]) ∧
    (reportedCases.contains false = true ∧ reportedCases.contains true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DeathFromIllnessAndFailureToRecover
