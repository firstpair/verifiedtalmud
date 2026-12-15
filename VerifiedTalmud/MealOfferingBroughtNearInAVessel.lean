import VerifiedTalmud.Catalog
/-! 14b:16–17. The flags mark bringing the meal offering near in its vessel and doing so at the southwest corner. One might think the offering itself must touch the altar; the vessel at the corner suffices. The flags mark that bringing to the priest is in a vessel and the analogy between “bring it to the priest” and “bring it near to the altar”. As the first is in a vessel, so is the second. -/
namespace Talmud.MealOfferingBroughtNearInAVessel
open Catalog

def paragraph16 : List String := ["מאי", "ודיו", "א\"ר", "אשי", "איצטריך", "ס\"ד", "אמינא", "תיבעי", "הגשת", "מנחה", "גופה", "קמשמע", "לן"]
def paragraph17 : List String := ["ואימא", "הכי", "נמי", "אמר", "קרא", "והקריבה", "אל", "הכהן", "וגו'", "והגישה", "אל", "המזבח", "מה", "הקרבה", "אצל", "כהן", "בכלי", "אף", "הגשה", "אצל", "מזבח", "בכלי"]

def words : List String := paragraph16 ++ paragraph17
abbrev sufficient (inVessel atCorner : Bool) := inVessel && atCorner
abbrev nearingInVessel (presentedToPriestInVessel analogy : Bool) := presentedToPriestInVessel && analogy

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 2).take 2 = ["א\"ר", "אשי"]) else
  false

theorem textualCase (v c : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 4).take 7 = ["איצטריך", "ס\"ד", "אמינא", "תיבעי", "הגשת", "מנחה", "גופה"]) ∧
    (sufficient true true = true ∧ sufficient false c = false ∧ sufficient v false = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases c <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 25).take 10 = ["מה", "הקרבה", "אצל", "כהן", "בכלי", "אף", "הגשה", "אצל", "מזבח", "בכלי"]) ∧
    (nearingInVessel true true = true ∧ nearingInVessel p false = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.MealOfferingBroughtNearInAVessel
