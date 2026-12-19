import VerifiedTalmud.Catalog
/-! 87b:3–6. Model the restricted reading of standing crop as grain subject to ḥalla. The vineyard has the imperfect clusters obligation and the grain has ḥalla. Each is missing the distinctive property of the other. The continuation combines the analogies. At this step, entitlement while completing work on a crop is independent of the two special obligations. The proof leaves later objections open. -/
namespace Talmud.GrapesGrainAndCompletion
open Catalog

def paragraph3 : List String := ["גמרינן", "מכרם", "מה", "כרם", "מיוחד", "דבר", "שגידולי", "קרקע", "ובשעת", "גמר", "מלאכה", "פועל", "אוכל", "בו", "אף", "כל", "דבר", "שגידולי", "קרקע", "בשעת", "גמר", "מלאכה", "פועל", "אוכל", "בו"]
def paragraph4 : List String := ["מה", "לכרם", "שכן", "חייב", "בעוללות", "גמרינן", "מקמה", "קמה", "גופה", "מנא", "לן", "דכתיב", "(דברים", "כג,", "כו)", "כי", "תבא", "בקמת", "רעך", "וקטפת", "מלילות", "בידך"]
def paragraph5 : List String := ["מה", "לקמה", "שכן", "חייבת", "בחלה", "וממאי", "דהאי", "קמה", "קמה", "דמתחייבת", "בחלה", "היא", "דלמא", "כל", "קמה", "קאמר", "רחמנא"]
def paragraph6 : List String := ["אתיא", "קמה", "קמה", "כתיב", "הכא", "כי", "תבא", "בקמת", "רעך", "וכתיב", "התם", "(דברים", "טז,", "ט)", "מהחל", "חרמש", "בקמה", "מה", "התם", "קמה", "דמיחייבא", "בחלה", "אף", "הכא", "נמי", "קמה", "דמיחייבא", "בחלה"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6
def context87bp7 : List String := ["איכא", "למיפרך", "מה", "לקמה", "שכן", "חייבת", "בחלה", "כרם", "יוכיח", "מה", "לכרם", "שכן", "חייב", "בעוללות", "קמה", "תוכיח"]
def context87bp8 : List String := ["וחזר", "הדין", "לא", "ראי", "זה", "כראי", "זה", "הצד", "השוה", "שבהן", "שכן", "דבר", "שגידולי", "קרקע", "ובשעת", "גמר", "מלאכה", "פועל", "אוכל", "בו", "אף", "כל", "דבר", "שגידולי", "קרקע", "בשעת", "גמר", "מלאכה", "פועל", "אוכל", "בו"]
inductive Kind where
  | vine | grain | otherCrop
  deriving DecidableEq
def special (k : Kind) := (k == .vine, k == .grain)
def proposed (grows finalStage : Bool) (_k : Kind) := grows && finalStage

theorem textualCase (k : Kind) :
    ((words.drop 0).take 2 = ["גמרינן", "מכרם"] ∧
     (words.drop 6).take 5 = ["שגידולי", "קרקע", "ובשעת", "גמר", "מלאכה"] ∧
     (words.drop 27).take 5 = ["שכן", "חייב", "בעוללות", "גמרינן", "מקמה"] ∧
     (words.drop 49).take 3 = ["שכן", "חייבת", "בחלה"] ∧
     (words.drop 64).take 3 = ["אתיא", "קמה", "קמה"] ∧
     (words.drop 86).take 6 = ["אף", "הכא", "נמי", "קמה", "דמיחייבא", "בחלה"]) ∧
    (((context87bp7.drop 7).take 9 = ["כרם", "יוכיח", "מה", "לכרם", "שכן", "חייב", "בעוללות", "קמה", "תוכיח"]) ∧ (special .vine = (true,false) ∧ special .grain = (false,true) ∧ special k ≠ (true,true))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (k : Kind) (g f : Bool) :
    ((words.drop 14).take 11 = ["אף", "כל", "דבר", "שגידולי", "קרקע", "בשעת", "גמר", "מלאכה", "פועל", "אוכל", "בו"]) ∧
    (((context87bp7.drop 7).take 9 = ["כרם", "יוכיח", "מה", "לכרם", "שכן", "חייב", "בעוללות", "קמה", "תוכיח"] ∧ (context87bp8.drop 7).take 13 = ["הצד", "השוה", "שבהן", "שכן", "דבר", "שגידולי", "קרקע", "ובשעת", "גמר", "מלאכה", "פועל", "אוכל", "בו"]) ∧ ((proposed g f k = true ↔ g = true ∧ f = true) ∧ proposed g f k = proposed g f .otherCrop)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [proposed]

end Talmud.GrapesGrainAndCompletion
