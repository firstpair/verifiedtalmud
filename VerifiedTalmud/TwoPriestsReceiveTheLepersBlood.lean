import VerifiedTalmud.Catalog
/-! 61b:7–8. Taking is like putting, with the priest’s own body; the flags mark blood for the leper and blood for the altar. One in his hand for the leper, one in a vessel for the altar: two. -/
namespace Talmud.TwoPriestsReceiveTheLepersBlood
open Catalog

def paragraph7 : List String := ["תנו", "רבנן", "(ויקרא", "יד,", "יד)", "ולקח", "מדם", "האשם", "יכול", "בכלי", "ת\"ל", "ונתן", "מה", "נתינה", "בעצמו", "של", "כהן", "אף", "לקיחה", "בעצמו", "של", "כהן"]
def paragraph8 : List String := ["יכול", "אף", "למזבח", "כן", "ת\"ל", "(ויקרא", "יד,", "יג)", "כי", "כחטאת", "האשם", "הוא", "מה", "חטאת", "טעונה", "כלי", "אף", "אשם", "טעון", "כלי", "נמצאת", "אתה", "אומר", "אשם", "מצורע", "שני", "כהנים", "מקבלים", "את", "דמו", "אחד", "ביד", "ואחד", "בכלי", "זה", "שקבל", "בכלי", "בא", "לו", "אצל", "מזבח", "וזה", "שקיבל", "ביד", "בא", "לו", "אצל", "מצורע"]

def words : List String := paragraph7 ++ paragraph8
abbrev byHand (forLeper forAltar : Bool) : Bool := forLeper && !forAltar
abbrev receivers (inHand inVessel : Nat) : Nat := inHand + inVessel

theorem textualCase (l a : Bool) :
    ((words.drop 12).take 10 = ["מה", "נתינה", "בעצמו", "של", "כהן", "אף", "לקיחה", "בעצמו", "של", "כהן"]) ∧
    (byHand l a = true ↔ l = true ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases a <;> decide

theorem consequence  :
    ((words.drop 47).take 9 = ["שני", "כהנים", "מקבלים", "את", "דמו", "אחד", "ביד", "ואחד", "בכלי"]) ∧
    (receivers 1 1 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoPriestsReceiveTheLepersBlood
