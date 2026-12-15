import VerifiedTalmud.Catalog
/-! 53a:10–11. Compare descent from the southern ramp with exit from the Sanctuary on the west side of the altar. Transfer proximity across the analogy while varying the point of approach. -/
namespace Talmud.AdjacentBaseOnLeavingTheRamp
open Catalog

def paragraph10 : List String := ["שירי", "הדם", "כו':", "ת\"ר", "אל", "יסוד", "מזבח", "זה", "יסוד", "דרומי", "אתה", "אומר", "זה", "יסוד", "דרומי", "או", "אינו", "אלא", "יסוד", "מערבי"]
def paragraph11 : List String := ["וילמד", "סתום", "מן", "המפורש", "אמרת", "ילמד", "ירידתו", "מן", "הכבש", "ליציאתו", "מן", "ההיכל", "מה", "יציאתו", "מן", "ההיכל", "בסמוך", "לו", "אף", "ירידתו", "מן", "הכבש", "בסמוך", "לו:"]

def words : List String := paragraph10 ++ paragraph11
inductive Base where | south | west deriving DecidableEq
abbrev nearby (ramp : Bool) := if ramp then Base.south else Base.west
abbrev isNearby (ramp : Bool) (b : Base) := nearby ramp = b

theorem textualCase (r : Bool) :
    ((words.drop 7).take 13 = ["זה", "יסוד", "דרומי", "אתה", "אומר", "זה", "יסוד", "דרומי", "או", "אינו", "אלא", "יסוד", "מערבי"]) ∧
    (isNearby r .west ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (b : Base) :
    ((words.drop 32).take 12 = ["מה", "יציאתו", "מן", "ההיכל", "בסמוך", "לו", "אף", "ירידתו", "מן", "הכבש", "בסמוך", "לו:"]) ∧
    (¬ (isNearby true b ∧ isNearby false b)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.AdjacentBaseOnLeavingTheRamp
