import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 33b:12–14. The flags record that the passage involves an oath and a priest. The murderer’s passage lacks an oath and that of the suspected wife involves a priest. A true flag marks a monetary claim. The abbreviation refers to Rabbi Akiva. -/
namespace Talmud.OrClausesAndOaths
open Catalog

def paragraph12 : List String := ["(במדבר", "ה,", "יד)", "אואין", "דסוטה", "יוכיחו", "שהן", "אואין", "ויש", "עמהן", "שבועה", "ומדברים", "שלא", "בתביעת", "ממון"]
def paragraph13 : List String := ["דנין", "אואין", "שיש", "עמהן", "שבועה", "ואין", "עמהן", "כהן", "מאואין", "שיש", "עמהן", "שבועה", "ואין", "עמהן", "כהן", "ואל", "יוכיחו", "אואין", "דרוצח", "שאין", "עמהן", "שבועה", "ואל", "יוכיחו", "אואין", "דסוטה", "שאע\"פ", "שיש", "עמהן", "שבועה", "יש", "עמהן", "כהן"]
def paragraph14 : List String := ["ר\"ע", "אומר", "(ויקרא", "ה,", "ה)", "והיה", "כי", "יאשם", "לאחת", "מאלה", "יש", "מאלה", "שהוא", "חייב", "ויש", "מאלה", "שהוא", "פטור", "הא", "כיצד", "תבעו", "ממון", "חייב", "ד\"א", "פטור"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev comparable (oath priest : Bool) := oath && !priest


def participant (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((paragraph14.drop 0).take 1 = ["ר\"ע"]) else
  false

theorem textualCase (o p : Bool) :
    (participant «rabbi-akiva» = true) ∧
    (((words.drop 15).take 8 = ["דנין", "אואין", "שיש", "עמהן", "שבועה", "ואין", "עמהן", "כהן"]) ∧
    (comparable o p = true ↔ o = true ∧ p = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases o <;> cases p <;> decide

theorem consequence (m : Bool) :
    (participant «rabbi-akiva» = true) ∧
    (((words.drop 68).take 3 = ["תבעו", "ממון", "חייב"]) ∧
    ((fun (money : Bool) => money) m = true ↔ m = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.OrClausesAndOaths
