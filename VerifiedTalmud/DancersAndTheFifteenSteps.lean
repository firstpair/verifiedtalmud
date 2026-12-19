import VerifiedTalmud.Catalog
/-! 51a:17. For the dancers and the Levites record the featured torch, instrumental and vocal roles in that order. False means the role is not assigned in the description. Both groups sing. The continuation locates the Levites on fifteen descending steps. Exhibit a reversible numbering of steps and psalms in opposite directions. The text states a correspondence without assigning a specific psalm to any step. -/
namespace Talmud.DancersAndTheFifteenSteps
open Catalog

def words : List String := ["חסידים", "ואנשי", "מעשה", "היו", "מרקדין", "בפניהם"]

def context51bp1 : List String := ["באבוקות", "של", "אור", "שבידיהן", "ואומרים", "לפניהם", "דברי", "שירות", "ותושבחות", "והלוים", "בכנורות", "ובנבלים", "ובמצלתים", "ובחצוצרות", "ובכלי", "שיר", "בלא", "מספר", "על", "חמש", "עשרה", "מעלות", "היורדות", "מעזרת", "ישראל", "לעזרת", "נשים", "כנגד", "חמש", "עשרה", "(מעלות)", "שבתהלים", "שעליהן", "לוים", "עומדין", "בכלי", "שיר", "ואומרים", "שירה"]
def performance (dancers : Bool) := (dancers, !dancers, true)
def reverseIndex (i : Nat) := 16 - i

theorem textualCase (party : Bool) :
    ((words.drop 0).take 6 = ["חסידים", "ואנשי", "מעשה", "היו", "מרקדין", "בפניהם"]) ∧
    (((context51bp1.drop 0).take 9 = ["באבוקות", "של", "אור", "שבידיהן", "ואומרים", "לפניהם", "דברי", "שירות", "ותושבחות"] ∧ (context51bp1.drop 32).take 7 = ["שעליהן", "לוים", "עומדין", "בכלי", "שיר", "ואומרים", "שירה"]) ∧ ((performance party).1 ≠ (performance (!party)).1 ∧ (performance party).2.1 ≠ (performance (!party)).2.1 ∧ (performance party).2.2 = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases party <;> decide

theorem consequence (i : Nat) :
    ((words.drop 3).take 3 = ["היו", "מרקדין", "בפניהם"]) ∧
    (((context51bp1.drop 19).take 13 = ["חמש", "עשרה", "מעלות", "היורדות", "מעזרת", "ישראל", "לעזרת", "נשים", "כנגד", "חמש", "עשרה", "(מעלות)", "שבתהלים"] ∧ (context51bp1.drop 32).take 7 = ["שעליהן", "לוים", "עומדין", "בכלי", "שיר", "ואומרים", "שירה"]) ∧ (1 ≤ i → i ≤ 15 → 1 ≤ reverseIndex i ∧ reverseIndex i ≤ 15 ∧ reverseIndex (reverseIndex i) = i)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold reverseIndex
  omega

end Talmud.DancersAndTheFifteenSteps
