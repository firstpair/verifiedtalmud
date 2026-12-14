import VerifiedTalmud.Catalog
/-! 21a:13–14. Restrict to cases in which benefit does not exceed loss. Compare the two measures invoked in Rav Naḥman bar Yitzḥak’s objection. Represent the two proposed layouts. At a corner the goods can lie directly in the animal’s path. A doorway rules out neither layout on its own. -/
namespace Talmud.NahmanCornerShop
open Catalog

def paragraph13 : List String := ["מתיב", "רב", "נחמן", "בר", "יצחק", "מפתח", "החנות", "משלמת", "מה", "שנהנית", "היכי", "משכחת", "לה", "פשיטא", "במחזרת", "וקאמר", "(מר)", "מה", "שנהנית", "מה", "שנהנית", "אין", "מה", "שהזיקה", "לא"]
def paragraph14 : List String := ["הוא", "מותיב", "לה", "והוא", "מפרק", "לה", "דקיימא", "בקרן", "זוית"]

def words : List String := paragraph13 ++ paragraph14
def distinguishes (benefit loss : Nat) := benefit ≠ loss

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 2).take 1 = ["נחמן"]) else
  false

theorem textualCase (b l : Nat) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 5).take 5 = ["מפתח", "החנות", "משלמת", "מה", "שנהנית"] ∧
     (words.drop 19).take 6 = ["מה", "שנהנית", "אין", "מה", "שהזיקה", "לא"]) ∧
    (b ≤ l → (distinguishes b l ↔ 0 < l - b)) := by
  refine ⟨by decide, ?_⟩
  unfold distinguishes
  omega

theorem consequence (atDoor inPath : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 25).take 9 = ["הוא", "מותיב", "לה", "והוא", "מפרק", "לה", "דקיימא", "בקרן", "זוית"]) ∧
    ((atDoor && !inPath) ≠ atDoor ↔ atDoor = true ∧ inPath = true) := by
  refine ⟨by decide, ?_⟩
  cases atDoor <;> cases inPath <;> decide

end Talmud.NahmanCornerShop
