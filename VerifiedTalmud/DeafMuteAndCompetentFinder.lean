import VerifiedTalmud.Catalog
/-! 8a:9–12. Versions of the statement numbered 1 and 2; in the first the deaf-mute acquires, the competent person does not. Since the competent person lifted it for himself and does not acquire, he cannot transfer it, so the deaf-mute does not acquire either. -/
namespace Talmud.DeafMuteAndCompetentFinder
open Catalog

def paragraph9 : List String := ["בשלמא", "חרש", "קנה", "דקא", "מגבה", "ליה", "בן", "דעת", "אלא", "פקח", "במאי", "קנה"]
def paragraph10 : List String := ["אלא", "אימא", "חרש", "קנה", "פקח", "לא", "קנה", "ומאי", "מגו", "מגו", "דשני", "חרשין", "בעלמא", "קנו", "האי", "נמי", "קני"]
def paragraph11 : List String := ["האי", "מאי", "אם", "תמצא", "לומר", "המגביה", "מציאה", "לחבירו", "קנה", "חבירו", "הני", "מילי", "היכא", "דקא", "מגבה", "ליה", "אדעתא", "דחבריה", "האי", "אדעתא", "דידיה", "קא", "מגבה", "ליה", "איהו", "לא", "קני", "לאחריני", "מקני"]
def paragraph12 : List String := ["אלא", "אימא", "מתוך", "שלא", "קנה", "פקח", "לא", "קנה", "חרש"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12
abbrev deafAcquires (version : Nat) : Bool := version == 1
abbrev competentAcquires (version : Nat) : Bool := false

theorem textualCase  :
    ((words.drop 12).take 7 = ["אלא", "אימא", "חרש", "קנה", "פקח", "לא", "קנה"]) ∧
    (deafAcquires 1 = true ∧ competentAcquires 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 58).take 9 = ["אלא", "אימא", "מתוך", "שלא", "קנה", "פקח", "לא", "קנה", "חרש"]) ∧
    (deafAcquires 2 = false ∧ competentAcquires 2 = deafAcquires 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DeafMuteAndCompetentFinder
