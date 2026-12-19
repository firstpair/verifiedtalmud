import VerifiedTalmud.Catalog
/-! 35b:22–23. Take all other conditions for liability as given. The Mishnah accepts an appellation as well as the explicit Name. On the challenge’s reading, the analogy requires the explicit Name. The two readings differ exactly for an appellation. -/
namespace Talmud.WitnessOathAppellations
open Catalog

def paragraph22 : List String := ["ובכל", "כנויין", "הרי", "אלו", "חייבין", "כו':"]
def paragraph23 : List String := ["ורמינהי", "(במדבר", "ה,", "כא)", "יתן", "ה'", "אותך", "לאלה", "ולשבועה", "מה", "ת\"ל", "והלא", "כבר", "נאמר", "והשביע", "הכהן", "את", "האשה", "בשבועת", "האלה", "לפי", "שנא'", "(ויקרא", "ה,", "א)", "ושמעה", "קול", "אלה", "נאמר", "כאן", "אלה", "ונאמר", "להלן", "אלה", "מה", "להלן", "שבועה", "אף", "כאן", "שבועה", "מה", "להלן", "בשם", "אף", "כאן", "בשם"]

def words : List String := paragraph22 ++ paragraph23
def sufficientName (requiresExplicit explicitName : Bool) : Bool :=
  !requiresExplicit || explicitName

theorem textualCase  :
    ((words.drop 0).take 5 = ["ובכל", "כנויין", "הרי", "אלו", "חייבין"]) ∧
    (sufficientName false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (explicitName : Bool) :
    ((words.drop 46).take 6 = ["מה", "להלן", "בשם", "אף", "כאן", "בשם"]) ∧
    (sufficientName false explicitName ≠ sufficientName true explicitName ↔ explicitName = false) := by
  refine ⟨by decide, ?_⟩
  cases explicitName <;> decide

end Talmud.WitnessOathAppellations
