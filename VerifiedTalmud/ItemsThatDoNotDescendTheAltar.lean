import VerifiedTalmud.Catalog
/-! 84a:5–6. The flags mark that the item ascended the altar and that its disqualification arose in the sanctuary (left overnight, taken out, impure, wrong time or place). One might think libations offered the next day stand apart; the mishna teaches that once up they do not descend. Items left overnight, taken out of the courtyard, or impure, among others, do not descend once on the altar. -/
namespace Talmud.ItemsThatDoNotDescendTheAltar
open Catalog

def paragraph5 : List String := ["ס\"ד", "אמינא", "הואיל", "ואמר", "מר", "(במדבר", "כט,", "יח)", "מנחתם", "ונסכיהם", "בלילה", "מנחתם", "ונסכיהם", "למחר", "כנסכים", "הבאין", "בפני", "עצמן", "דמו", "ומודי", "ר\"ש", "דלא", "ירדו", "קמ\"ל:"]
def paragraph6 : List String := ["מתני׳", "אלו", "אם", "עלו", "לא", "ירדו", "הלן", "והיוצא", "והטמא", "ושנשחט", "חוץ", "לזמנו", "וחוץ", "למקומו", "ושקבלו", "פסולין", "וזרקו", "את", "דמו"]

def words : List String := paragraph5 ++ paragraph6
abbrev staysOnAltar (ascended disqualifiedAfterSlaughter : Bool) : Bool := ascended && disqualifiedAfterSlaughter

theorem textualCase (d : Bool) :
    ((words.drop 11).take 3 = ["מנחתם", "ונסכיהם", "למחר"]) ∧
    (staysOnAltar true true = true ∧ staysOnAltar false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (a : Bool) :
    ((words.drop 25).take 8 = ["אלו", "אם", "עלו", "לא", "ירדו", "הלן", "והיוצא", "והטמא"]) ∧
    (staysOnAltar true true = true ∧ staysOnAltar a false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.ItemsThatDoNotDescendTheAltar
