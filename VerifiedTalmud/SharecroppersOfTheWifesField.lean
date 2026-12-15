import VerifiedTalmud.Catalog
/-! 80a:9–10. The first flag says the sharecroppers entered with the husband in mind, the second that the husband has departed (for instance by divorce). On the first side of the dilemma they depart only when both hold; if they entered for the land itself they stay. Rava bar Rav Ḥanan (רבא בר רב חנן) compares them to one who planted without permission: his expenses and the enhancement are assessed and he receives the smaller sum. The numbers are the expense and the gain. The speaker is left unnamed: the catalog has Rabbah bar Rav Ḥanan, and the identification of the Rava spelling with him is not assumed here. -/
namespace Talmud.SharecroppersOfTheWifesField
open Catalog

def paragraph9 : List String := ["איבעיא", "להו", "בעל", "שהוריד", "אריסין", "תחתיו", "מהו", "אדעתא", "דבעל", "נחית", "איסתליק", "ליה", "בעל", "איסתליקו", "להו", "או", "דלמא", "אדעתא", "דארעא", "נחית", "וארעא", "כי", "קיימא", "לאריסי", "קיימא"]
def paragraph10 : List String := ["מתקיף", "לה", "רבא", "בר", "רב", "חנן", "מ\"ש", "מהיורד", "לתוך", "שדה", "חבירו", "ונטעה", "שלא", "ברשות", "שמין", "לו", "וידו", "על", "התחתונה"]

def words : List String := paragraph9 ++ paragraph10
abbrev staysOn (forHusband husbandLeft : Bool) : Bool := !(forHusband && husbandLeft)
abbrev unauthorizedPlanterPaid (expense gain : Nat) : Nat := if expense ≤ gain then expense else gain

theorem textualCase (f h : Bool) :
    ((words.drop 7).take 8 = ["אדעתא", "דבעל", "נחית", "איסתליק", "ליה", "בעל", "איסתליקו", "להו"]) ∧
    (staysOn f h = false ↔ f = true ∧ h = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases h <;> decide

theorem consequence (e g : Nat) :
    ((words.drop 39).take 5 = ["שמין", "לו", "וידו", "על", "התחתונה"]) ∧
    (unauthorizedPlanterPaid e g ≤ e ∧ unauthorizedPlanterPaid e g ≤ g) := by
  refine ⟨by decide, ?_⟩
  unfold unauthorizedPlanterPaid
  split <;> omega

end Talmud.SharecroppersOfTheWifesField
