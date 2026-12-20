import VerifiedTalmud.Catalog
/-! 78b:10–11, 78b:22. Test three necessary conditions together at the act of slaughter. A crust that forms later does not change the value at that instant. The rule for another designation spans the thanksgiving animal, the inauguration ram and both festival lambs. For the thanksgiving animal distinguish improper time or place in the preceding clause, which preserves consecration of the bread. -/
namespace Talmud.CrustAtTheMomentOfSlaughter
open Catalog

def paragraph10 : List String := ["שחטה", "עד", "שלא", "קרמו", "פניה", "בתנור:"]
def paragraph11 : List String := ["מנא", "הני", "מילי", "דתנו", "רבנן", "(ויקרא", "ז,", "יג)", "על", "חלות", "לחם", "חמץ", "יקריב", "קרבנו", "על", "זבח", "מלמד", "שאין", "הלחם", "קדוש", "אלא", "אם", "כן", "קרמו", "פניה", "בתנור", "יקריב", "קרבנו", "על", "זבח", "מלמד", "שאין", "הלחם", "קדוש", "אלא", "בשחיטת", "הזבח", "זבח", "תודת", "מלמד", "שאם", "שחט", "שלא", "לשמן", "לא", "קדש", "הלחם"]
def paragraph22 : List String := ["שחטה", "שלא", "לשמה", "וכן", "איל", "המילואים", "וכן", "שני", "כבשי", "עצרת", "ששחטן", "שלא", "לשמן", "לא", "קדש", "הלחם:"]
def context78bp20 : List String := ["מתני׳", "שחטה", "חוץ", "לזמנה", "וחוץ", "למקומה", "קדש", "הלחם", "שחטה", "ונמצאת", "טריפה", "לא", "קדש", "הלחם"]
def words : List String := paragraph10 ++ paragraph11 ++ paragraph22

def passes (crust slaughter ownPurpose : Bool) := crust && slaughter && ownPurpose

theorem necessary (c s p : Bool) :
    ((words.drop 0).take 6 = ["שחטה", "עד", "שלא", "קרמו", "פניה", "בתנור:"] ∧
     (words.drop 37).take 6 = ["שאין", "הלחם", "קדוש", "אלא", "בשחיטת", "הזבח"]) ∧
    (passes c s p = true ↔ c = true ∧ s = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases s <;> cases p <;> decide

theorem wrongDedication (c s : Bool) :
    ((context78bp20.drop 1).take 7 = ["שחטה", "חוץ", "לזמנה", "וחוץ", "למקומה", "קדש", "הלחם"] ∧
     (words.drop 56).take 13 = ["וכן", "איל", "המילואים", "וכן", "שני", "כבשי", "עצרת", "ששחטן", "שלא", "לשמן", "לא", "קדש", "הלחם:"]) ∧
    (passes c s false = false ∧ passes true true true ≠ passes true true false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases s <;> decide

end Talmud.CrustAtTheMomentOfSlaughter
