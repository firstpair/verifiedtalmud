import VerifiedTalmud.Catalog
/-! 24a:14. Track the two features of the townspeople’s particular example. They acknowledge pain and cite the purpose they perceived as grounds for leaving him alone. An instance of their argument includes the injury. This formalizes the reported analogy without generalizing their request. -/
namespace Talmud.TheTownspeopleAndThePurposeOfReproof
open Catalog

def words : List String := ["אתו", "עבדיה", "ורמו", "ליה", "סודרא", "בצואריה", "וקא", "מצערו", "ליה", "אמרו", "(ליה)", "בני", "מאתיה", "שבקיה", "דהא", "נמי", "מצער", "לן", "כיון", "דחזינן", "דכל", "מיליה", "לשום", "שמים", "לא", "אמרי", "ליה", "מידי", "ושבקינן", "ליה", "אתון", "נמי", "שבקוהו"]

abbrev inference109 (hurt forHeaven : Bool) := hurt && forHeaven

theorem textualCase (h : Bool) :
    ((words.drop 14).take 4 = ["דהא", "נמי", "מצער", "לן"] ∧
     (words.drop 18).take 6 = ["כיון", "דחזינן", "דכל", "מיליה", "לשום", "שמים"] ∧
     (words.drop 28).take 2 = ["ושבקינן", "ליה"]) ∧
    (inference109 true h = true ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (p h : Bool) :
    ((words.drop 16).take 2 = ["מצער", "לן"] ∧
     (words.drop 22).take 2 = ["לשום", "שמים"] ∧
     (words.drop 30).take 3 = ["אתון", "נמי", "שבקוהו"]) ∧
    (inference109 p h = true → p = true ∧ h = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases h <;> decide

end Talmud.TheTownspeopleAndThePurposeOfReproof
