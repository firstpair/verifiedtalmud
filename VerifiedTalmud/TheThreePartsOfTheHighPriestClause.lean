import VerifiedTalmud.Catalog
/-! 49a:4. Separate the two classes in the reply on 49b. For ordinary burials excluding both classes for every kin status requires both exclusions. The continuation treats the plural as covering blood from two bodies for tent impurity. Express the quarter as four sixteenths and bound each contribution below that. Do not equate this threshold with the nazirite’s separate shaving rule. -/
namespace Talmud.TheThreePartsOfTheHighPriestClause
open Catalog

def words : List String := ["(ויקרא", "כא,", "יא)", "ועל", "כל", "נפשות", "מת", "לא", "יבא", "למה", "לי"]
def context49ap1 : List String := ["ולר\"ע", "מכדי", "לא", "שנא", "כהן", "גדול", "לחודיה", "ולא", "שנא", "כ\"ג", "והוא", "נזיר", "נפקא", "מלאחיו", "לאביו", "ולאמו", "למה", "לי"]
def context49bp1 : List String := ["על", "כל", "לאפוקי", "רחוקים", "מת", "לאפוקי", "קרובים", "נפשות", "לאפוקי", "רביעית", "דם", "שיצא", "משני", "מתים", "שמטמא", "באהל", "שנאמר", "על", "כל", "נפשות", "מת", "לא", "יבא:"]


def excluded (distant near : Bool) (kin : Bool) := if kin then near else distant

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((context49ap1.drop 0).take 1 = ["ולר\"ע"]) else
  false

theorem bothClasses (d n : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (context49bp1.drop 0).take 7 = ["על", "כל", "לאפוקי", "רחוקים", "מת", "לאפוקי", "קרובים"] ∧
     (words.drop 3).take 8 = ["ועל", "כל", "נפשות", "מת", "לא", "יבא", "למה", "לי"]) ∧
    ((excluded d n true && excluded d n false) = true ↔ d = true ∧ n = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases n <;> decide

theorem plural (a b : Nat) :
    ((context49bp1.drop 9).take 7 = ["רביעית", "דם", "שיצא", "משני", "מתים", "שמטמא", "באהל"] ∧
     (words.drop 5).take 4 = ["נפשות", "מת", "לא", "יבא"]) ∧
    (a < 4 → b < 4 → a + b = 4 → 0 < a ∧ 0 < b ∧ (a = 1 ∨ a = 2 ∨ a = 3)) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TheThreePartsOfTheHighPriestClause
