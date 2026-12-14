import VerifiedTalmud.Catalog
/-! 116b:6–8. The first flag marks a gentile’s slaughter, the second the time after Rabbi Yehoshua retracted his reason for forbidding gentile cheese, as the English explains. The mishna rules the rennet a carcass. One ruling follows the view before the retraction, the other after it; after it the rennet itself is permitted. -/
namespace Talmud.RennetOfAGentilesSlaughter
open Catalog

def paragraph6 : List String := ["ושמואל", "אמר", "חדא", "קתני", "קבת", "שחיטת", "עובד", "כוכבים", "נבלה"]
def paragraph7 : List String := ["ומי", "אמר", "שמואל", "הכי", "והאמר", "שמואל", "מפני", "מה", "אסרו", "גבינת", "העובדי", "כוכבים", "מפני", "שמעמידין", "אותה", "בעור", "קבת", "נבלה", "הא", "קבה", "גופה", "שריא"]
def paragraph8 : List String := ["לא", "קשיא", "כאן", "קודם", "חזרה", "כאן", "לאחר", "חזרה:"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev rennetForbidden (gentileSlaughter afterRetraction : Bool) : Bool := gentileSlaughter && !afterRetraction

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 1 = ["ושמואל"]) else
  false

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 4).take 5 = ["קבת", "שחיטת", "עובד", "כוכבים", "נבלה"]) ∧
    (rennetForbidden true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 33).take 5 = ["כאן", "קודם", "חזרה", "כאן", "לאחר"]) ∧
    (rennetForbidden true true = false ∧ rennetForbidden false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.RennetOfAGentilesSlaughter
