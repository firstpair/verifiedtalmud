import VerifiedTalmud.Catalog
/-! 108b:5–6. Shmuel, cited by Rav Yehuda, assigns the two clauses to different teachers. Number the first husband 1 and the other man 2. A refusal cancels a bill only when it is directed at the man who gave it. -/
namespace Talmud.RefusalAndWhoseBill
open Catalog

def paragraph5 : List String := ["אמר", "רב", "יהודה", "אמר", "שמואל", "תברא", "מי", "ששנה", "זו", "לא", "שנה", "זו"]
def paragraph6 : List String := ["אמר", "רבא", "ומאי", "קושיא", "ודלמא", "מיאון", "דידיה", "מבטל", "גט", "דידיה", "מיאון", "דחבריה", "לא", "מבטל", "גיטא", "דידיה", "ומאי", "שנא", "מיאון", "דחבריה", "דלא", "מבטל", "גיטא", "דידיה", "איידי", "דמכרת", "ברמיזותיו", "וקריצותיו", "אזל", "משבש", "ומייתי", "לה", "מיאון", "דידיה", "נמי", "לא", "ליבטל", "גיטא", "דידיה", "דאיידי", "דמכרת", "ברמיזותיו", "וקריצותיו", "אזיל", "משבש", "ומייתי", "לה"]

def words : List String := paragraph5 ++ paragraph6
abbrev cancelsBill (manRefused billGiver : Nat) : Bool := manRefused == billGiver

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 2 = ["רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 4).take 1 = ["שמואל"]) else
  if p = «rava» then decide ((words.drop 13).take 1 = ["רבא"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rava» = true ∧
     (words.drop 5).take 7 = ["תברא", "מי", "ששנה", "זו", "לא", "שנה", "זו"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rava» = true ∧
     (words.drop 17).take 5 = ["מיאון", "דידיה", "מבטל", "גט", "דידיה"]) ∧
    (cancelsBill 1 1 = true ∧ cancelsBill 2 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RefusalAndWhoseBill
