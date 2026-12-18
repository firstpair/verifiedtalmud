import VerifiedTalmud.Catalog
/-! 7a:15–16. The aligned translation here and at 7a:13 identifies the other witnesses as Rabbi Yehoshua and Rabbi Papeyyas. They allow for delayed calculation. Take p as the earlier cutoff and a as the last day of Adar. The mishna counts beginnings. Compare an entry included for a beginning with a proposal to include any boundary. The first of Nisan only ends the prior opportunity to intercalate. -/
namespace Talmud.TheEndOfTheIntercalationWindow
open Catalog

def paragraph15 : List String := ["ואידך", "מידע", "ידיע", "דשתא", "מעברתא", "בחושבנא", "תליא", "מלתא", "וסברי", "חושבנא", "הוא", "דלא", "סליק", "להו", "לרבנן", "עד", "האידנא"]
def paragraph16 : List String := ["ותנא", "דידן", "בהתחלה", "קמיירי", "בהפסקה", "לא", "קמיירי:"]

def words : List String := paragraph15 ++ paragraph16
abbrev window1498 (purim endAdar day : Nat) := purim < day ∧ day ≤ endAdar
abbrev listed1498 (begins : Bool) := begins
def inPassage (p : Person) : Bool := [«rabbi-yehoshua-b-hananyah»,«rabbi-pappeyas»].contains p

theorem textualCase (p a d : Nat) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-pappeyas» = true ∧
     (words.drop 0).take 8 = ["ואידך", "מידע", "ידיע", "דשתא", "מעברתא", "בחושבנא", "תליא", "מלתא"] ∧
     (words.drop 8).take 9 = ["וסברי", "חושבנא", "הוא", "דלא", "סליק", "להו", "לרבנן", "עד", "האידנא"]) ∧
    ((window1498 p a d → ¬window1498 p a (a+1)) ∧ (window1498 p a a ↔ p < a)) := by
  refine ⟨by decide, ?_⟩
  unfold window1498
  omega

theorem consequence (b e : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-pappeyas» = true ∧
     (words.drop 17).take 7 = ["ותנא", "דידן", "בהתחלה", "קמיירי", "בהפסקה", "לא", "קמיירי:"]) ∧
    (listed1498 b ≠ (b || e) ↔ b = false ∧ e = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases e <;> decide

end Talmud.TheEndOfTheIntercalationWindow
