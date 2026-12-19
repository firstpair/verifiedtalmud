import VerifiedTalmud.Catalog
/-! 4a:13–16. In Rav’s reading, record the ransom category and the four further heads of personal injury in that order. These are features of liability, not a sum payable in one case. Restrict the model to the two explanations offered here, the forewarned ox and a sleeper’s normal movements. Neither explanation by itself covers both examples. -/
namespace Talmud.RavsOxAndHumanComparison
open Catalog

def paragraph13 : List String := ["ומאי", "לא", "הרי"]
def paragraph14 : List String := ["ה\"ק", "לא", "ראי", "השור", "שמשלם", "את", "הכופר", "כראי", "האדם", "שאין", "משלם", "את", "הכופר", "ולא", "ראי", "האדם", "שחייב", "בארבעה", "דברים", "כראי", "השור", "שאין", "בו", "ארבעה", "דברים"]
def paragraph15 : List String := ["הצד", "השוה", "שבהן", "שדרכן", "להזיק", "וכי", "שור", "דרכו", "להזיק", "במועד", "ומועד", "דרכו", "להזיק", "כיון", "דאייעד", "אורחיה", "הוא"]
def paragraph16 : List String := ["אדם", "דרכו", "להזיק", "בישן", "ישן", "דרכו", "להזיק", "כיון", "דכייף", "ופשיט", "אורחיה", "הוא"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16
def context4ap12 : List String := ["ורב", "נמי", "הא", "קתני", "אדם", "בסיפא", "אמר", "לך", "רב", "ההוא", "למחשביה", "בהדי", "מועדין", "הוא", "דאתא"]
def additional (ox : Bool) := (ox, !ox)
def habitual (ox warned asleep : Bool) := if ox then warned else asleep
def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((context4ap12.drop 6).take 3 = ["אמר", "לך", "רב"]) else
  false

theorem textualCase (ox : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 0).take 3 = ["ומאי", "לא", "הרי"] ∧
     (words.drop 6).take 10 = ["השור", "שמשלם", "את", "הכופר", "כראי", "האדם", "שאין", "משלם", "את", "הכופר"] ∧
     (words.drop 18).take 10 = ["האדם", "שחייב", "בארבעה", "דברים", "כראי", "השור", "שאין", "בו", "ארבעה", "דברים"]) ∧
    ((additional ox).1 ≠ (additional ox).2 ∧ additional ox ≠ additional (!ox)) := by
  refine ⟨by decide, ?_⟩
  cases ox <;> decide

theorem consequence (w s : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 28).take 5 = ["הצד", "השוה", "שבהן", "שדרכן", "להזיק"] ∧
     (words.drop 41).take 4 = ["כיון", "דאייעד", "אורחיה", "הוא"] ∧
     (words.drop 48).take 1 = ["בישן"] ∧
     (words.drop 52).take 5 = ["כיון", "דכייף", "ופשיט", "אורחיה", "הוא"]) ∧
    ((habitual true w s = true ∧ habitual false w s = true) ↔ w = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases s <;> decide

end Talmud.RavsOxAndHumanComparison
