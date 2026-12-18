import VerifiedTalmud.Catalog
/-! 32a:6–9. The flags say whether both parties were walking alike and whether one performs the act. Both have pleasure, but he performs the act, so liability stays with him. -/
namespace Talmud.BothWalkingOrOneActing
open Catalog

def paragraph6 : List String := ["אלא", "הא", "קתני", "שלזה", "רשות", "להלך", "ולזה", "רשות", "להלך"]
def paragraph7 : List String := ["התם", "תרוייהו", "כהדדי", "נינהו", "הכא", "איהו", "קעביד", "מעשה"]
def paragraph8 : List String := ["והיא", "לא", "והכתיב", "(ויקרא", "יח,", "כט)", "ונכרתו", "הנפשות", "העושות", "מקרב", "עמם"]
def paragraph9 : List String := ["הנאה", "לתרוייהו", "אית", "להו", "איהו", "מעשה", "הוא", "דקעביד:"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9
abbrev liable2401 (bothWalking heActs : Bool) : Bool := heActs && !bothWalking

theorem textualCase  :
    ((words.drop 9).take 8 = ["התם", "תרוייהו", "כהדדי", "נינהו", "הכא", "איהו", "קעביד", "מעשה"]) ∧
    (liable2401 true false = false ∧ liable2401 false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 28).take 8 = ["הנאה", "לתרוייהו", "אית", "להו", "איהו", "מעשה", "הוא", "דקעביד:"]) ∧
    (liable2401 false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BothWalkingOrOneActing
