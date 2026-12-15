import VerifiedTalmud.Catalog
/-! 99b:15. The first flag marks contempt for another before a scholar, the second contempt for a scholar himself, the third the first view. On the first view the epikoros is one who shows contempt for another before a scholar. On the second view the epikoros shows contempt for a scholar himself, and one who interprets the Torah inappropriately is like Manasseh son of Hezekiah, king of Judah. -/
namespace Talmud.InterpreterLikeManasseh
open Catalog

def words : List String := ["בשלמא", "למ\"ד", "המבזה", "חבירו", "בפני", "ת\"ח", "אפיקורוס", "הוי", "מבזה", "תלמיד", "חכם", "עצמו", "מגלה", "פנים", "בתורה", "שלא", "כהלכה", "הוי", "אלא", "למ\"ד", "מבזה", "תלמיד", "חכם", "עצמו", "אפיקורוס", "הוי", "מגלה", "פנים", "בתורה", "כגון", "מאי", "כגון", "מנשה", "בן", "חזקיה"]

abbrev epikoros (contemptBefore contemptOf firstView : Bool) : Bool := if firstView then contemptBefore else contemptOf
abbrev exampleOf (secondView : Bool) : Option Person := if secondView then some «menasseh-(king-of-judah)» else none

def inPassage (p : Person) : Bool :=
  if p = «menasseh-(king-of-judah)» then decide ((words.drop 32).take 3 = ["מנשה", "בן", "חזקיה"]) else
  false

theorem textualCase (b o : Bool) :
    (inPassage «menasseh-(king-of-judah)» = true ∧
     (words.drop 2).take 6 = ["המבזה", "חבירו", "בפני", "ת\"ח", "אפיקורוס", "הוי"]) ∧
    (epikoros b o true = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases o <;> decide

theorem consequence  :
    (inPassage «menasseh-(king-of-judah)» = true ∧
     (words.drop 31).take 4 = ["כגון", "מנשה", "בן", "חזקיה"]) ∧
    (exampleOf true = some «menasseh-(king-of-judah)») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.InterpreterLikeManasseh
