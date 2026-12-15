import VerifiedTalmud.Catalog
/-! 123a:18–19. Measure the garment in an even number of equal units. Test the strict majority condition underlying the concern. The first flag records reluctance to tear and the second Rabbah’s concern about observers before nightfall. Model only his first objection. -/
namespace Talmud.RabbahsObjectionToTheImmersedGarment
open Catalog

def paragraph18 : List String := ["דמיגו", "דלא", "חס", "עלה", "ואטבלה", "לא", "חייס", "עלה", "וקרע", "לה", "רובה", "אבל", "טלית", "שאינה", "טבולת", "יום", "לא", "גזרה", "דלמא", "לא", "אתי", "למיקרעה", "רובה"]
def paragraph19 : List String := ["אמר", "רבה", "שתי", "תשובות", "בדבר", "חדא", "שמא", "יאמרו", "טבילה", "בת", "יומא", "עולה", "ועוד"]

def words : List String := paragraph18 ++ paragraph19
abbrev majority (torn total : Nat) := total < 2 * torn
abbrev concerns (immersed visible : Bool) := (!immersed, immersed && visible)

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 24).take 1 = ["רבה"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 8).take 3 = ["וקרע", "לה", "רובה"] ∧
     (words.drop 18).take 5 = ["דלמא", "לא", "אתי", "למיקרעה", "רובה"]) ∧
    (0 < n → ¬ majority n (2*n) ∧ majority (n+1) (2*n)) := by
  refine ⟨by decide, ?_⟩
  unfold majority
  omega

theorem consequence (v : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 23).take 12 = ["אמר", "רבה", "שתי", "תשובות", "בדבר", "חדא", "שמא", "יאמרו", "טבילה", "בת", "יומא", "עולה"]) ∧
    (concerns true v = (false,v) ∧ concerns false v = (true,false)) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.RabbahsObjectionToTheImmersedGarment
