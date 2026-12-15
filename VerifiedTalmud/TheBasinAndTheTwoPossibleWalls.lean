import VerifiedTalmud.Catalog
/-! 59a:2–7. Classify the objections in the text without assuming the proposed placement is finally accepted. In the northern alternative, equal sanctity shifts the reference from the Sanctuary wall to the Entrance Hall wall. -/
namespace Talmud.TheBasinAndTheTwoPossibleWalls
open Catalog

def paragraph2 : List String := ["מאי", "קסבר", "אי", "קסבר", "כוליה", "מזבח", "בדרום", "קאי", "נוקמיה", "מכותל", "היכל", "ולדרום", "בין", "אולם", "למזבח"]
def paragraph3 : List String := ["ואי", "נמי", "קסבר", "קדושת", "היכל", "ואולם", "חדא", "היא", "נוקמיה", "מכותל", "אולם", "ולדרום", "בבין", "אולם", "למזבח"]
def paragraph4 : List String := ["אי", "נמי", "קסבר", "חציו", "בצפון", "וחציו", "בדרום", "נוקמיה", "מכותל", "היכל", "ולדרום", "בין", "אולם", "ולמזבח"]
def paragraph5 : List String := ["ואי", "נמי", "קסבר", "קדושת", "האולם", "והיכל", "חדא", "היא", "נוקמיה", "מכותל", "אולם", "ולדרום", "בין", "אולם", "ולמזבח", "אלא", "לאו", "משום", "דקסבר", "כוליה", "מזבח", "בצפון"]
def paragraph6 : List String := ["כי", "נמי", "מוקמת", "לה", "מכותל", "היכל", "ולצפון", "ה\"ל", "בין", "אולם", "ולמזבח"]
def paragraph7 : List String := ["ונוקמה", "מכותל", "אולם", "ולצפון", "בבין", "אולם", "ולמזבח"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7
inductive Altar where | south | divided | north deriving DecidableEq
inductive Wall where | sanctuary | hall deriving DecidableEq
abbrev anchor (equalSanctity : Bool) := if equalSanctity then Wall.hall else .sanctuary
abbrev southProposal (a : Altar) := a ≠ .north

theorem textualCase (a : Altar) :
    ((words.drop 4).take 4 = ["כוליה", "מזבח", "בדרום", "קאי"] ∧
     (words.drop 33).take 4 = ["חציו", "בצפון", "וחציו", "בדרום"] ∧
     (words.drop 63).take 3 = ["כוליה", "מזבח", "בצפון"]) ∧
    (southProposal a ↔ a = .south ∨ a = .divided) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (e : Bool) :
    ((words.drop 70).take 3 = ["מכותל", "היכל", "ולצפון"] ∧
     (words.drop 78).take 3 = ["מכותל", "אולם", "ולצפון"]) ∧
    (anchor e = .hall ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.TheBasinAndTheTwoPossibleWalls
