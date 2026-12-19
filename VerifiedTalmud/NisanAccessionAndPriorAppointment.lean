import VerifiedTalmud.Catalog
/-! 2b:5–6. Use an arbitrary positive number of days served by each in the same regnal year. Even one day by the predecessor at the beginning counts. No exclusivity of credit is assumed. At accession in Nisan distinguish actual earlier rule from treating an earlier designation as rule. Even for a royal son the latter counting procedure is rejected. -/
namespace Talmud.NisanAccessionAndPriorAppointment
open Catalog

def paragraph5 : List String := ["מת", "בניסן", "ועמד", "אחר", "תחתיו", "בניסן", "מונין", "שנה", "לזה", "ולזה", "פשיטא", "מהו", "דתימא", "כי", "אמרינן", "יום", "אחד", "בשנה", "חשוב", "שנה", "בסוף", "שנה", "אבל", "בתחלת", "שנה", "לא", "אמרינן", "קמ\"ל"]
def paragraph6 : List String := ["מת", "באדר", "ועמד", "אחר", "תחתיו", "בניסן", "מונין", "ראשונה", "לראשון", "ושניה", "לשני", "פשיטא", "לא", "צריכא", "דאימנו", "עליה", "מאדר", "ומלך", "בן", "מלך", "הוא", "מהו", "דתימא", "נימנו", "לי'", "תרתין", "שנין", "קמ\"ל"]

def words : List String := paragraph5 ++ paragraph6
def yearCredited (daysOfReign : Nat) := 0 < daysOfReign
def years (startedBeforeNisan : Bool) := if startedBeforeNisan then 2 else 1

theorem textualCase (old successor : Nat) :
    ((words.drop 0).take 10 = ["מת", "בניסן", "ועמד", "אחר", "תחתיו", "בניסן", "מונין", "שנה", "לזה", "ולזה"] ∧
     (words.drop 15).take 5 = ["יום", "אחד", "בשנה", "חשוב", "שנה"] ∧
     (words.drop 22).take 6 = ["אבל", "בתחלת", "שנה", "לא", "אמרינן", "קמ\"ל"]) ∧
    (1 ≤ old → 1 ≤ successor → yearCredited old ∧ yearCredited successor) := by
  refine ⟨by decide, ?_⟩
  unfold yearCredited
  omega

theorem consequence (appointed : Bool) :
    ((words.drop 28).take 6 = ["מת", "באדר", "ועמד", "אחר", "תחתיו", "בניסן"] ∧
     (words.drop 42).take 7 = ["דאימנו", "עליה", "מאדר", "ומלך", "בן", "מלך", "הוא"] ∧
     (words.drop 51).take 5 = ["נימנו", "לי'", "תרתין", "שנין", "קמ\"ל"]) ∧
    (years false ≠ years appointed ↔ appointed = true) := by
  refine ⟨by decide, ?_⟩
  cases appointed <;> decide

end Talmud.NisanAccessionAndPriorAppointment
