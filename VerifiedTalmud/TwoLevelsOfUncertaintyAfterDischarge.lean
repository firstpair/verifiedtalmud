import VerifiedTalmud.Catalog
/-! 29a:17. Assume sex is unknown. The first two flags indicate considering both birth schedules. Uncertainty about birth itself adds the separate menstrual schedule. These flags describe possibilities, not diagnoses. In Rabbi Yehoshua ben Levi’s case pregnancy was previously established. Apply his majority argument only with that premise, and test its effect independently of direct knowledge. -/
namespace Talmud.TwoLevelsOfUncertaintyAfterDischarge
open Catalog

def words : List String := ["מתני׳", "המפלת", "ואין", "ידוע", "מהו", "תשב", "לזכר", "ולנקבה", "אין", "ידוע", "אם", "ולד", "היה", "אם", "לאו", "תשב", "לזכר", "ולנקבה", "ולנדה"]
def context29ap18 : List String := ["גמ׳", "א\"ר", "יהושע", "בן", "לוי", "עברה", "נהר", "והפילה", "מביאה", "קרבן", "ונאכל", "הלך", "אחר", "רוב", "נשים", "ורוב", "נשים", "ולד", "מעליא", "ילדן"]
def context29ap20 : List String := ["מתני'", "בשלא", "הוחזקה", "עוברה", "וכי", "קאמר", "ריב\"ל", "כשהוחזקה", "עוברה"]


def casesToCheck (birthEstablished : Bool) := (true,true,!birthEstablished)
def established (known prior applyMajority : Bool) := known || (prior && applyMajority)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((context29ap18.drop 2).take 3 = ["יהושע", "בן", "לוי"]) else
  false

theorem possibilities (b : Bool) :
    ((words.drop 1).take 7 = ["המפלת", "ואין", "ידוע", "מהו", "תשב", "לזכר", "ולנקבה"] ∧
     (words.drop 8).take 7 = ["אין", "ידוע", "אם", "ולד", "היה", "אם", "לאו"]) ∧
    ((casesToCheck b).1 = true ∧ (casesToCheck b).2.1 = true ∧ ((casesToCheck b).2.2 = true ↔ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem prior (k p : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (context29ap20.drop 1).take 3 = ["בשלא", "הוחזקה", "עוברה"] ∧
     (words.drop 15).take 4 = ["תשב", "לזכר", "ולנקבה", "ולנדה"]) ∧
    (casesToCheck (established k p true) ≠ casesToCheck k ↔ k = false ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases p <;> decide

end Talmud.TwoLevelsOfUncertaintyAfterDischarge
