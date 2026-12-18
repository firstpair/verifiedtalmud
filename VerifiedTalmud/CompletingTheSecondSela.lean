import VerifiedTalmud.Catalog
/-! 27a:10–13. Each purchase costs four dinars. Compare feeding costs of four and three. Completion supplies the shortfall rather than a further whole sela. At a final value of eight dinars, generalize the arithmetic to feeding costs of at most four. The text explains the additional payment by concern over what observers might infer. -/
namespace Talmud.CompletingTheSecondSela
open Catalog

def paragraph10 : List String := ["א\"ה", "היינו", "רישא", "רישא", "דזבן", "בארבע", "ואשבחיה", "בארבעה", "אחרינא", "דחסר", "ליה", "תמניא", "סיפא", "דזבין", "איל", "בארבע", "ואשבחיה", "בתלתא", "ושוי", "תמניא"]
def paragraph11 : List String := ["אי", "הכי", "אימא", "סיפא", "ישלם", "סלע", "הא", "חסר", "ליה", "ז'", "מאי", "ישלם", "תשלום", "דסלע"]
def paragraph12 : List String := ["ואי", "ס\"ל", "דאין", "אדם", "מתכפר", "בשבח", "הקדש", "כי", "יהיב", "תשלום", "דסלע", "מאי", "הוי", "איל", "בן", "שתי", "סלעים", "בעינן", "וליכא", "לעולם", "קסבר", "אדם", "מתכפר", "בשבח", "הקדש"]
def paragraph13 : List String := ["אי", "הכי", "תשלום", "דסלע", "לא", "יתן", "היינו", "טעמא", "דקיהיב", "תשלומין", "דסלע", "גזירה", "שמא", "יאמרו", "איל", "פחות", "משתי", "סלעים", "מכפר"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13
abbrev expense1246 (feeding : Nat) := 4 + feeding
abbrev completion1246 (feeding : Nat) := 8 - expense1246 feeding

theorem textualCase  :
    ((words.drop 3).take 17 = ["רישא", "דזבן", "בארבע", "ואשבחיה", "בארבעה", "אחרינא", "דחסר", "ליה", "תמניא", "סיפא", "דזבין", "איל", "בארבע", "ואשבחיה", "בתלתא", "ושוי", "תמניא"] ∧
     (words.drop 30).take 4 = ["מאי", "ישלם", "תשלום", "דסלע"]) ∧
    (expense1246 4 = 8 ∧ expense1246 3 = 7 ∧ completion1246 4 = 0 ∧ completion1246 3 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Nat) :
    ((words.drop 53).take 6 = ["לעולם", "קסבר", "אדם", "מתכפר", "בשבח", "הקדש"] ∧
     (words.drop 70).take 8 = ["גזירה", "שמא", "יאמרו", "איל", "פחות", "משתי", "סלעים", "מכפר"]) ∧
    (f ≤ 4 → expense1246 f + completion1246 f = 8) := by
  refine ⟨by decide, ?_⟩
  unfold completion1246 expense1246
  omega

end Talmud.CompletingTheSecondSela
