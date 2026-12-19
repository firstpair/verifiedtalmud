import VerifiedTalmud.Catalog
/-! 6b:22–23. In that verse the term for human distinguishes people from animals. It does not settle the scope of the oil prohibition. The tanna teaching before Rabbi Elazar gives both directions. The prohibition covers a recipient exactly when that person is subject to the rule as an agent. -/
namespace Talmud.AnointingAgentAndRecipient
open Catalog

def paragraph22 : List String := ["והכתיב", "(יונה", "ד,", "יא)", "ואני", "לא", "אחוס", "על", "נינוה", "וגו'", "ההוא", "לאפוקי", "בהמה"]
def paragraph23 : List String := ["ואיבעית", "אימא", "כדקתני", "תנא", "קמיה", "דר\"א", "כל", "שישנו", "בסך", "ישנו", "בבל", "ייסך", "וכל", "שאינו", "בסך", "אינו", "בבל", "ייסך"]

def words : List String := paragraph22 ++ paragraph23
def recipientCovered (agentCovered : Bool) := agentCovered
def ninevehHuman (animal : Bool) := !animal

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 17).take 2 = ["קמיה", "דר\"א"]) else
  false

theorem textualCase (animal : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 4).take 9 = ["ואני", "לא", "אחוס", "על", "נינוה", "וגו'", "ההוא", "לאפוקי", "בהמה"]) ∧
    (ninevehHuman animal = true ↔ animal = false) := by
  refine ⟨by decide, ?_⟩
  cases animal <;> decide

theorem consequence (agent : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 19).take 12 = ["כל", "שישנו", "בסך", "ישנו", "בבל", "ייסך", "וכל", "שאינו", "בסך", "אינו", "בבל", "ייסך"]) ∧
    (recipientCovered agent = true ↔ agent = true) := by
  refine ⟨by decide, ?_⟩
  cases agent <;> decide

end Talmud.AnointingAgentAndRecipient
