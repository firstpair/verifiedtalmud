import VerifiedTalmud.Catalog
/-! 81b:12–15. Use the same stopping condition for both actors. Reaching either destination suffices. Assume assistance remains necessary. Compare the boundary path with the direct route requiring passage through vines. -/
namespace Talmud.TheLostTravelerAndTheVineyardBoundary
open Catalog

def paragraph12 : List String := ["התועה", "בין", "הכרמים", "מפסיג", "ויורד", "מפסיג", "ועולה:", "ת\"ר", "הרואה", "חבירו", "תועה", "בין", "הכרמים", "מפסיג", "ועולה", "מפסיג", "ויורד", "עד", "שמעלהו", "לעיר", "או", "לדרך", "וכן", "הוא", "שתועה", "בין", "הכרמים", "מפסיג", "ועולה", "מפסיג", "ויורד", "עד", "שיעלה", "לעיר", "או", "לדרך"]
def paragraph13 : List String := ["מאי", "וכן", "מהו", "דתימא", "חבירו", "הוא", "דידע", "להיכא", "מסלק", "דניפסוג", "אבל", "הוא", "דלא", "ידע", "להיכא", "קא", "סליק", "לא", "ניפסוג", "נהדריה", "נהדר", "בי", "מיצרי", "קמ\"ל"]
def paragraph14 : List String := ["הא", "דאורייתא", "הוא", "דתניא", "השבת", "גופו", "מניין", "ת\"ל", "(דברים", "כב,", "ב)", "והשבותו"]
def paragraph15 : List String := ["דאורייתא", "הוא", "דקאי", "בי", "מיצרי", "אתא", "הוא", "תקין", "דמפסיג", "ועולה", "מפסיג", "ויורד:"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15
abbrev stillLost (town road : Bool) := !(town || road)
abbrev route (stipulation boundary : Bool) := boundary || stipulation

theorem textualCase (t r : Bool) :
    ((words.drop 17).take 5 = ["עד", "שמעלהו", "לעיר", "או", "לדרך"] ∧
     (words.drop 22).take 5 = ["וכן", "הוא", "שתועה", "בין", "הכרמים"] ∧
     (words.drop 31).take 5 = ["עד", "שיעלה", "לעיר", "או", "לדרך"]) ∧
    (stillLost t r = false ↔ t = true ∨ r = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases r <;> decide

theorem consequence (b : Bool) :
    ((words.drop 64).take 3 = ["השבת", "גופו", "מניין"] ∧
     (words.drop 72).take 12 = ["דאורייתא", "הוא", "דקאי", "בי", "מיצרי", "אתא", "הוא", "תקין", "דמפסיג", "ועולה", "מפסיג", "ויורד:"]) ∧
    ((route true b ≠ route false b) ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.TheLostTravelerAndTheVineyardBoundary
