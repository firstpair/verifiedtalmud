import VerifiedTalmud.Catalog
/-! 64b:1–2. The flags mark that the father handed over the child and that he handed him to the priests of Molekh. Liability needs both. The flags mark that he handed the child over and that he passed him through. If either is missing he is not liable. -/
namespace Talmud.MolekhRequiresHandingOverAndPassing
open Catalog

def paragraph1 : List String := ["א\"ר", "ינאי", "אינו", "חייב", "עד", "שימסרנו", "למשרתי", "ע\"ז", "שנאמר", "(ויקרא", "יח,", "כא)", "ומזרעך", "לא", "תתן", "להעביר", "למולך"]
def paragraph2 : List String := ["תניא", "נמי", "הכי", "יכול", "העביר", "ולא", "מסר", "יהא", "חייב", "ת\"ל", "לא", "תתן", "מסר", "למולך", "ולא", "העביר", "יכול", "יהא", "חייב", "ת\"ל", "להעביר", "מסר", "והעביר", "שלא", "למולך", "יכול", "יהא", "חייב", "ת\"ל", "למולך"]

def words : List String := paragraph1 ++ paragraph2
abbrev yannaiCondition (handedOver toMolekhPriests : Bool) : Bool := handedOver && toMolekhPriests
abbrev molekhLiable (handedOver passedThrough : Bool) : Bool := handedOver && passedThrough

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yannai» then decide ((words.drop 1).take 1 = ["ינאי"]) else
  false

theorem textualCase (h p : Bool) :
    (inPassage «rabbi-yannai» = true ∧
     (words.drop 2).take 5 = ["אינו", "חייב", "עד", "שימסרנו", "למשרתי"]) ∧
    (yannaiCondition h p = true ↔ h = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases p <;> decide

theorem consequence (h p : Bool) :
    (inPassage «rabbi-yannai» = true ∧
     (words.drop 20).take 6 = ["יכול", "העביר", "ולא", "מסר", "יהא", "חייב"]) ∧
    (molekhLiable h p = false ↔ h = false ∨ p = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases p <;> decide

end Talmud.MolekhRequiresHandingOverAndPassing
