import VerifiedTalmud.Catalog
/-! 47b:6. The two paths of receipt described for the guilt offering. -/
namespace Talmud.HandAndVessel
open Catalog

def words : List String := ["יכול", "אף", "למזבח", "כן", "ת\"ל", "(ויקרא", "יד,", "יג)", "כי", "כחטאת", "האשם", "הוא", "מה", "חטאת", "טעונה", "כלי", "אף", "אשם", "טעון", "כלי", "נמצאת", "אתה", "אומר", "אשם", "מצורע", "שני", "כהנים", "מקבלין", "את", "דמו", "אחד", "ביד", "ואחד", "בכלי", "זה", "שקיבלו", "בכלי", "בא", "לו", "אצל", "מזבח", "וזה", "שקיבלו", "ביד", "בא", "לו", "אצל", "מצורע:"]

inductive Mode where | hand | vessel deriving DecidableEq
inductive Destination where | person | altar deriving DecidableEq
def route : Mode → Destination
  | .hand => .person
  | .vessel => .altar

theorem distinct (a b : Mode) :
    ((words.drop 30).take 4 = ["אחד", "ביד", "ואחד", "בכלי"] ∧
     (words.drop 34).take 7 = ["זה", "שקיבלו", "בכלי", "בא", "לו", "אצל", "מזבח"] ∧
     (words.drop 41).take 7 = ["וזה", "שקיבלו", "ביד", "בא", "לו", "אצל", "מצורע:"]) ∧
    (route a = route b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem coverage (d : Destination) :
    ((words.drop 25).take 5 = ["שני", "כהנים", "מקבלין", "את", "דמו"]) ∧
    (∃ m, route m = d) := by
  refine ⟨by decide, ?_⟩
  cases d with
  | person => exact ⟨.hand, rfl⟩
  | altar => exact ⟨.vessel, rfl⟩

end Talmud.HandAndVessel
