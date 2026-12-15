import VerifiedTalmud.Catalog
/-! 76a:6–9. First flag: the offering is of lesser sanctity; second: the view of Rabbi Yosei HaGelili. First flag: the thief disposed of the ox; second: he gave it to Heaven. A sale to a person makes Reuven’s ox Shimon’s; consecration leaves it known as Reuven’s ox, so no fourfold or fivefold payment. -/
namespace Talmud.ConsecratedStolenOxAndHeaven
open Catalog

def paragraph6 : List String := ["אלא", "הכא", "במאי", "עסקינן", "בקדשים", "קלים", "ואליבא", "דר'", "יוסי", "הגלילי", "דאמר", "קדשים", "קלים", "ממון", "בעלים", "הוא", "וברשותיה", "קיימי"]
def paragraph7 : List String := ["אבל", "קדשי", "קדשים", "מאי", "משלם", "תשלומי", "ד'", "וחמשה", "אדתני", "רישא", "גנב", "וטבח", "ואח\"כ", "הקדיש", "משלם", "תשלומי", "ד'", "וה'", "ליפלוג", "וליתני", "בדידה"]
def paragraph8 : List String := ["במה", "דברים", "אמורים", "בקדשים", "קלים", "אבל", "בקדשי", "קדשים", "משלם", "תשלומי", "ארבעה", "וחמשה"]
def paragraph9 : List String := ["אלא", "לעולם", "לא", "שנא", "קדשי", "קדשים", "ולא", "שנא", "קדשים", "קלים", "ודקשיא", "לך", "מה", "לי", "מכרו", "להדיוט", "מה", "לי", "מכרו", "לשמים", "מכרו", "להדיוט", "מעיקרא", "תורא", "דראובן", "והשתא", "תורא", "דשמעון", "מכרו", "לשמים", "מעיקרא", "תורא", "דראובן", "והשתא", "תורא", "דראובן:"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9
abbrev ownersProperty (lesserSanctity yoseView : Bool) : Bool := lesserSanctity && yoseView
abbrev fourfold (sold toHeaven : Bool) : Bool := sold && !toHeaven

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 9).take 1 = ["הגלילי"]) else
  false

theorem textualCase (y l : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 10).take 6 = ["דאמר", "קדשים", "קלים", "ממון", "בעלים", "הוא"]) ∧
    (ownersProperty true true = true ∧ ownersProperty false y = false ∧ ownersProperty l false = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> cases l <;> decide

theorem consequence (h : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 79).take 6 = ["מכרו", "לשמים", "מעיקרא", "תורא", "דראובן", "והשתא"]) ∧
    (fourfold true false = true ∧ fourfold true true = false ∧ fourfold false h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.ConsecratedStolenOxAndHeaven
