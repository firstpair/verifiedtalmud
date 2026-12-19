import VerifiedTalmud.Catalog
/-! 2b:10–11. Consider only a document effective from now on failure to return. At assessment after twelve months both readings agree for death within the period, whereas illness tests the proposed generalization supporting Rava. A preference to spare her levirate marriage explains a special death rule. Both policies fit the observation on death. Only the general one extends it to illness. -/
namespace Talmud.DeathAsEvidenceAboutIllness
open Catalog

def paragraph10 : List String := ["ואלא", "מסיפא", "מעכשיו", "אם", "לא", "באתי", "מכאן", "ועד", "י\"ב", "חדש", "ומת", "בתוך", "שנים", "עשר", "חדש", "הרי", "זה", "גט", "מת", "והוא", "הדין", "לחלה"]
def paragraph11 : List String := ["דלמא", "מת", "דוקא", "דלא", "ניחא", "ליה", "דתפול", "קמי", "יבם"]

def words : List String := paragraph10 ++ paragraph11
def context2bp5 : List String := ["אמר", "רבא", "ולענין", "גיטין", "אינו", "כן", "אלמא", "קסבר", "רבא", "אין", "אונס", "בגיטין"]
def effective (elapsed : Nat) (returned death general : Bool) :=
  decide (12 ≤ elapsed) && !returned && (death || general)
def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context2bp5.drop 0).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (t : Nat) (back died : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 2).take 16 = ["מעכשיו", "אם", "לא", "באתי", "מכאן", "ועד", "י\"ב", "חדש", "ומת", "בתוך", "שנים", "עשר", "חדש", "הרי", "זה", "גט"] ∧
     (words.drop 18).take 4 = ["מת", "והוא", "הדין", "לחלה"]) ∧
    (((context2bp5.drop 9).take 3 = ["אין", "אונס", "בגיטין"]) ∧ (effective t back died true ≠ effective t back died false ↔ 12 ≤ t ∧ back = false ∧ died = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases back <;> cases died <;> simp [effective]

theorem consequence (general : Bool) :
    ((words.drop 22).take 9 = ["דלמא", "מת", "דוקא", "דלא", "ניחא", "ליה", "דתפול", "קמי", "יבם"]) ∧
    (effective 12 false true general = true ∧ (effective 12 false false general = true ↔ general = true)) := by
  refine ⟨by decide, ?_⟩
  cases general <;> decide

end Talmud.DeathAsEvidenceAboutIllness
