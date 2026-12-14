import VerifiedTalmud.Catalog
/-! 5a:6–7. Above four cubits he is not obliged, but if he built another wall up against it, the whole cost is charged to him. The first flag says he claims to have paid before the due date, the second that the view is Reish Lakish’s. For Reish Lakish he is not believed; Abaye and Rava say people do pay early. -/
namespace Talmud.CourtyardWallAndPaymentWithinTheTerm
open Catalog

def paragraph6 : List String := ["מד'", "אמות", "ולמעלן", "אין", "מחייבין", "אותו", "סמך", "לו", "כותל", "אחר", "אע\"פ", "שלא", "נתן", "עליו", "את", "התקרה", "מגלגלין", "עליו", "את", "הכל", "בחזקת", "שלא", "נתן", "עד", "שיביא", "ראיה", "שנתן:"]
def paragraph7 : List String := ["גמ׳", "אמר", "ריש", "לקיש", "הקובע", "זמן", "לחבירו", "ואמר", "לו", "פרעתיך", "בתוך", "זמני", "אינו", "נאמן", "ולואי", "שיפרע", "בזמנו", "אביי", "ורבא", "דאמרי", "תרוייהו", "עביד", "איניש", "דפרע", "בגו", "זימניה", "זימנין", "דמתרמו", "ליה", "זוזי", "אמר", "איזיל", "איפרעיה"]

def words : List String := paragraph6 ++ paragraph7
abbrev obligedToShare (heightCubits : Nat) (builtAdjoiningWall : Bool) : Bool := heightCubits ≤ 4 || builtAdjoiningWall
abbrev believed (paidWithinTerm lakishView : Bool) : Bool := !(paidWithinTerm && lakishView)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 28).take 4 = ["אמר", "ריש", "לקיש", "הקובע"]) else
  if p = «abaye» then decide ((words.drop 44).take 3 = ["אביי", "ורבא", "דאמרי"]) else
  if p = «rava» then decide ((words.drop 44).take 3 = ["אביי", "ורבא", "דאמרי"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 6).take 4 = ["סמך", "לו", "כותל", "אחר"]) ∧
    (obligedToShare 8 false = false ∧ obligedToShare 8 true = true ∧ obligedToShare 4 b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (x : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 39).take 5 = ["אינו", "נאמן", "ולואי", "שיפרע", "בזמנו"]) ∧
    (believed true true = false ∧ believed true false = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.CourtyardWallAndPaymentWithinTheTerm
