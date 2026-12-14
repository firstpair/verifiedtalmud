import VerifiedTalmud.Catalog
/-! 31a:2–4. The first flag marks retroactive acquisition, the second that the debtor failed to pay on time. Abaye says retroactively: once the debtor defaults, the collateral was the creditor’s from the start. Rava says from now on. The first flag marks that the debt for the field is owed as movable money, the second that orphans’ movables are bound to a creditor. Because orphans’ movables are not bound to a creditor, Reuven’s sons may claim the money Shimon owes. -/
namespace Talmud.CreditorCollectsRetroactivelyOrFromNow
open Catalog

def paragraph2 : List String := ["אביי", "אמר", "למפרע", "הוא", "גובה", "כיון", "דמטא", "זמניה", "ולא", "פרעיה", "איגלאי", "מילתא", "למפרע", "דמעיקרא", "ברשותיה", "הוה", "קאי", "ושפיר", "אקדיש", "ושפיר", "זבין", "ורבא", "אמר", "מכאן", "ולהבא", "הוא", "גובה", "כיון", "דאילו", "הוו", "ליה", "זוזי", "הוה", "מסליק", "להו", "בזוזי", "אישתכח", "דהשתא", "קא", "קני"]
def paragraph3 : List String := ["ומי", "אמר", "רבא", "הכי", "והאמר", "רמי", "בר", "חמא", "ראובן", "שמכר", "שדה", "לשמעון", "באחריות", "וזקפן", "עליו", "במלוה", "ומת", "ראובן", "ואתא", "בעל", "חוב", "דראובן", "וטריף", "ליה", "משמעון", "ואתא", "שמעון", "ופייסיה", "בזוזי"]
def paragraph4 : List String := ["דינא", "הוא", "דאתו", "בני", "ראובן", "ואמרי", "ליה", "לשמעון", "אנן", "מטלטלי", "שבק", "אבון", "גבך", "ומטלטלי", "דיתמי", "לבעל", "חוב", "לא", "משתעבדי"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev creditorOwnedAtStart (retroactive defaulted : Bool) : Bool := retroactive && defaulted
abbrev sonsMayClaim (owedMovables orphansMovablesBound : Bool) : Bool := owedMovables && !orphansMovablesBound

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 3 = ["אביי", "אמר", "למפרע"]) else
  if p = «rava» then decide ((words.drop 21).take 3 = ["ורבא", "אמר", "מכאן"]) else
  if p = «rami-b-hama» then decide ((words.drop 45).take 3 = ["רמי", "בר", "חמא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rami-b-hama» = true ∧
     (words.drop 0).take 5 = ["אביי", "אמר", "למפרע", "הוא", "גובה"]) ∧
    (creditorOwnedAtStart true d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (m : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «rami-b-hama» = true ∧
     (words.drop 82).take 6 = ["ומטלטלי", "דיתמי", "לבעל", "חוב", "לא", "משתעבדי"]) ∧
    (sonsMayClaim m false = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.CreditorCollectsRetroactivelyOrFromNow
