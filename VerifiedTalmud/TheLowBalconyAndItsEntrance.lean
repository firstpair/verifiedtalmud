import VerifiedTalmud.Catalog
/-! 60a:6. Beruna asks Yehuda at 60a:5. Test this explanation with the rest fenced and the partition in place. Height is in handbreadths and entrance width in cubits. Keep the balcony height and partition fixed. Test the width bound in the proposed case only. -/
namespace Talmud.TheLowBalconyAndItsEntrance
open Catalog

def words : List String := ["הכא", "במאי", "עסקינן", "דלא", "גבוה", "מרפסת", "עשרה", "ואי", "לא", "גבוה", "מרפסת", "עשרה", "כי", "עביד", "דקה", "מאי", "הוי", "במגופפת", "עד", "עשר", "אמות", "דכיון", "דעביד", "דקה", "איסתלוקי", "איסתלק", "מהכא"]

def context60ap5 : List String := ["רמי", "ליה", "רב", "ברונא", "לרב", "יהודה", "במעצרתא", "דבי", "רב", "חנינא", "מי", "אמר", "שמואל", "תורת", "מחיצה", "עליו", "והאמר", "רב", "נחמן", "אמר", "שמואל", "אנשי", "מרפסת", "ואנשי", "חצר", "ששכחו", "ולא", "עירבו", "אם", "יש", "לפניה", "דקה", "ארבעה", "אינה", "אוסרת", "ואם", "לאו", "אוסרת"]
abbrev entrance1957 (height gap : Nat) := height < 10 ∧ gap ≤ 10
def inPassage (p : Person) : Bool :=
  if p = «rav-berona» then decide ((context60ap5.drop 2).take 2 = ["רב", "ברונא"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((context60ap5.drop 4).take 2 = ["לרב", "יהודה"]) else
  false

theorem textualCase (h g : Nat) :
    (inPassage «rav-berona» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 3).take 4 = ["דלא", "גבוה", "מרפסת", "עשרה"] ∧
     (words.drop 17).take 4 = ["במגופפת", "עד", "עשר", "אמות"]) ∧
    ((entrance1957 h 10 ↔ h < 10) ∧ ¬ entrance1957 10 g) := by
  refine ⟨by decide, ?_⟩
  unfold entrance1957
  omega

theorem consequence (h g : Nat) :
    (inPassage «rav-berona» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 21).take 6 = ["דכיון", "דעביד", "דקה", "איסתלוקי", "איסתלק", "מהכא"]) ∧
    (entrance1957 h g ∧ ¬ entrance1957 h (g+1) ↔ h < 10 ∧ g = 10) := by
  refine ⟨by decide, ?_⟩
  unfold entrance1957
  omega

end Talmud.TheLowBalconyAndItsEntrance
