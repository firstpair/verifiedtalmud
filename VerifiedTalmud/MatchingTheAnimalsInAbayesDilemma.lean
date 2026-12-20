import VerifiedTalmud.Catalog
/-! 27a:7, 27a:8–9, 27a:10–11. In Abaye’s examples at most one sacred animal is blemished. Count each intended substitution as one prohibited act. Redemption, if intended for this one, saves precisely one. Compare the two proposed intentions only. Pairing like with like includes one redemption. In the competing crossed reading both are substitutions. All three ordinary animals are whole. Hold two substitutions fixed. Distinguish consistent wording from a preference for the permitted route on the last pair without deciding the dilemma. -/
namespace Talmud.MatchingTheAnimalsInAbayesDilemma
open Catalog

def paragraph7 : List String := ["ואת\"ל", "כל", "היכא", "דאיכא", "היתרא", "לא", "שביק", "איניש", "ועביד", "איסורא", "היו", "לפניו", "שתי", "בהמות", "של", "קודש", "ואחת", "מהן", "בעלת", "מום", "ושתי", "בהמות", "של", "חולין", "ואחת", "מהן", "בעלת", "מום", "ואמר", "הרי", "אלו", "תחת", "אלו", "מהו"]
def paragraph8 : List String := ["מי", "אמר", "תמימה", "תחת", "תמימה", "לאתפוסי", "בעלת", "מום", "תחת", "בעלת", "מום", "לאחולי"]
def paragraph9 : List String := ["או", "דלמא", "תמימה", "דחולין", "תחת", "בעלת", "מום", "דהקדש", "בעלת", "מום", "דחולין", "תחת", "תמימה", "דהקדש", "ותרוייהו", "לקי"]
def paragraph10 : List String := ["ואם", "תמצי", "לומר", "כל", "היכא", "דאיכא", "היתירא", "לא", "עביד", "איסורא", "ולאחולי", "הוא", "ולא", "לקי", "היו", "לפניו", "שלש", "בהמות", "של", "קדש", "ואחת", "מהן", "בעלת", "מום", "ושלשה", "בהמות.", "של", "חולין", "תמימות", "ואמר", "הרי", "אלו", "תחת", "אלו"]
def paragraph11 : List String := ["מי", "אמרינן", "מדתמימות", "תחת", "תמימות", "לאתפוסי", "תמימות", "נמי", "תחת", "בעלת", "מום", "לאתפוסי", "או", "דלמא", "הכא", "נמי", "כל", "היכא", "דאיכא", "היתירא", "לא", "עביד", "איסורא", "וההיא", "בתרייתא", "לאחולי", "הוי"]
def context27ap5 : List String := ["בעי", "אביי", "היו", "לפניו", "שתי", "בהמות", "של", "קדש", "בעלות", "מום", "ושתי", "בהמות", "של", "חולין", "תמימות", "ואמר", "הרי", "אלו", "תחת", "אלו", "מהו"]
def context27ap6 : List String := ["מי", "אמר", "לאתפוסי", "ולקי", "או", "דלמא", "כל", "היכא", "דאיכא", "היתרא", "לא", "שביק", "איניש", "היתרא", "ועביד", "איסורא"]
def words : List String := paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11

def violations (pairs : Nat) (redeemsOne : Bool) :=
  pairs - (if redeemsOne then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context27ap5.drop 0).take 2 = ["בעי", "אביי"]) else
  false

theorem oneWayOut (n : Nat) :
    (inPassage «abaye» = true ∧
     (context27ap6.drop 10).take 6 = ["לא", "שביק", "איניש", "היתרא", "ועביד", "איסורא"] ∧
     (words.drop 12).take 8 = ["שתי", "בהמות", "של", "קודש", "ואחת", "מהן", "בעלת", "מום"]) ∧
    (1 ≤ n → violations n true + 1 = violations n false) := by
  refine ⟨by decide, ?_⟩
  simp [violations] <;> omega

theorem crossingThePairs :
    (inPassage «abaye» = true ∧
     (words.drop 40).take 6 = ["בעלת", "מום", "תחת", "בעלת", "מום", "לאחולי"] ∧
     (words.drop 60).take 2 = ["ותרוייהו", "לקי"]) ∧
    (violations 2 true = 1 ∧ violations 2 false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem threePairs (redeem : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 78).take 8 = ["שלש", "בהמות", "של", "קדש", "ואחת", "מהן", "בעלת", "מום"] ∧
     (words.drop 108).take 8 = ["או", "דלמא", "הכא", "נמי", "כל", "היכא", "דאיכא", "היתירא"]) ∧
    (violations 3 redeem = 2 ↔ redeem = true) := by
  refine ⟨by decide, ?_⟩
  cases redeem <;> decide

end Talmud.MatchingTheAnimalsInAbayesDilemma
