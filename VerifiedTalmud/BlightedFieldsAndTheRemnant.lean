import VerifiedTalmud.Catalog
/-! 106a:4–7. The suggested sign of personal misfortune is some surviving land. Measure losses within the owner’s holdings. Fix the leased plot as damaged and use the response about the tenant’s own holdings. -/
namespace Talmud.BlightedFieldsAndTheRemnant
open Catalog

def paragraph4 : List String := ["נשתדפו", "כל", "שדותיו", "של", "מחכיר", "ואשתדוף", "נמי", "הא", "בהדייהו", "ולא", "אשתדוף", "רובא", "דבאגא", "מאי", "מי", "אמרינן", "כיון", "דלא", "אשתדוף", "רובא", "דבאגא", "לא", "מנכי", "ליה", "או", "דלמא", "כיון", "דאשתדוף", "כולהו", "ארעתיה", "מצי", "אמר", "ליה", "האי", "משום", "לתך", "דידך", "הוא", "דהא", "משתדפו", "כל", "שדותיך"]
def paragraph5 : List String := ["מסתברא", "דאמר", "ליה", "אי", "משום", "לתאי", "דידי", "הוה", "משתייר", "לי", "פורתא", "כדכתיב", "(ירמיהו", "מב,", "ב)", "כי", "נשארנו", "מעט", "מהרבה"]
def paragraph6 : List String := ["נשתדפו", "כל", "שדותיו", "של", "חוכר", "ואשתדוף", "רובא", "דבאגא", "ואשתדוף", "נמי", "הא", "בהדייהו", "מאי", "מי", "אמרינן", "כיון", "דאשתדוף", "רובא", "דבאגא", "מנכי", "ליה", "או", "דלמא", "כיון", "דאשתדוף", "כולהו", "ארעתיה", "מצי", "אמר", "ליה", "משום", "לתך", "דידך", "הוא", "דהא", "משתדפו", "כל", "שדותיך", "מסתברא", "דאמר", "ליה", "משום", "לתאך", "הוא"]
def paragraph7 : List String := ["אמאי", "הכא", "נמי", "נימא", "ליה", "אי", "משום", "לתאי", "דידי", "הוא", "הוה", "משייר", "לי", "פורתא", "דהוה", "מקיים", "בי", "כי", "נשארנו", "מעט", "מהרבה", "משום", "דאמר", "ליה", "אי", "הוה", "חזית", "לאישתיורי", "לך", "מידי", "הוה", "משתייר", "לך", "מדנפשך"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7
abbrev rentCut (majority tenantTotal : Bool) := majority && !tenantTotal
abbrev remnant (lost total : Nat) := lost < total

def inPassage (p : Person) : Bool :=
  if p = «jeremiah» then decide ((words.drop 54).take 1 = ["(ירמיהו"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «jeremiah» = true ∧
     (words.drop 0).take 5 = ["נשתדפו", "כל", "שדותיו", "של", "מחכיר"] ∧
     (words.drop 49).take 4 = ["הוה", "משתייר", "לי", "פורתא"]) ∧
    (¬ remnant n n ∧ remnant n (n+1)) := by
  refine ⟨by decide, ?_⟩
  unfold remnant
  omega

theorem consequence (m : Bool) :
    (inPassage «jeremiah» = true ∧
     (words.drop 61).take 8 = ["נשתדפו", "כל", "שדותיו", "של", "חוכר", "ואשתדוף", "רובא", "דבאגא"] ∧
     (words.drop 135).take 4 = ["הוה", "משתייר", "לך", "מדנפשך"]) ∧
    (rentCut m false ≠ rentCut m true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.BlightedFieldsAndTheRemnant
