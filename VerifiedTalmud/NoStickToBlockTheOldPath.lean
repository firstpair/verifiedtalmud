import VerifiedTalmud.Catalog
/-! 28a:20–22. The first flag marks giving a route on the side, the second the Sages’ decree lest he give a crooked route, which Rav Zevid reports in Rava’s name. The first flag marks the side route he gave, the second its use by the public. What he gave stays given, while his own land does not return to him. -/
namespace Talmud.NoStickToBlockTheOldPath
open Catalog

def paragraph20 : List String := ["ת\"ש", "הרי", "שהיתה", "דרך", "הרבים", "עוברת", "בתוך", "שדהו", "נטלה", "ונתן", "להם", "מן", "הצד", "מה", "שנתן", "נתן", "ושלו", "לא", "הגיעו"]
def paragraph21 : List String := ["ואי", "אמרת", "עביד", "איניש", "דינא", "לנפשיה", "לנקוט", "פזרא", "וליתיב"]
def paragraph22 : List String := ["אמר", "רב", "זביד", "משמיה", "דרבא", "גזירה", "שמא", "יתן", "להם", "דרך", "עקלתון"]

def words : List String := paragraph20 ++ paragraph21 ++ paragraph22
abbrev mayReclaim (gaveSideRoute decree : Bool) := gaveSideRoute && !decree
abbrev routeValid (gave usedByMany : Bool) := gave && usedByMany

def inPassage (p : Person) : Bool :=
  if p = «rav-zevid» then decide ((words.drop 28).take 4 = ["אמר", "רב", "זביד", "משמיה"]) else
  if p = «rava» then decide ((words.drop 31).take 3 = ["משמיה", "דרבא", "גזירה"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-zevid» = true ∧
     inPassage «rava» = true ∧
     (words.drop 33).take 6 = ["גזירה", "שמא", "יתן", "להם", "דרך", "עקלתון"]) ∧
    (mayReclaim true true = false ∧ mayReclaim true false = true ∧ mayReclaim false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (p g : Bool) :
    (inPassage «rav-zevid» = true ∧
     inPassage «rava» = true ∧
     (words.drop 13).take 6 = ["מה", "שנתן", "נתן", "ושלו", "לא", "הגיעו"]) ∧
    (routeValid true true = true ∧ routeValid false p = false ∧ routeValid g false = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases g <;> decide

end Talmud.NoStickToBlockTheOldPath
