import VerifiedTalmud.Catalog
/-! 108b:7. Rav Yehuda reports Shmuel’s contradiction at 108b:5. Rava answers at 108b:6. The husband already tried to sway her and failed. The concern is removed only when he tried and failed. -/
namespace Talmud.AlreadyTriedToSwayHer
open Catalog

def words : List String := ["הא", "כבר", "שבשא", "ולא", "אישבשא"]

def context108bp6 : List String := ["אמר", "רבא", "ומאי", "קושיא", "ודלמא", "מיאון", "דידיה", "מבטל", "גט", "דידיה", "מיאון", "דחבריה", "לא", "מבטל", "גיטא", "דידיה", "ומאי", "שנא", "מיאון", "דחבריה", "דלא", "מבטל", "גיטא", "דידיה", "איידי", "דמכרת", "ברמיזותיו", "וקריצותיו", "אזל", "משבש", "ומייתי", "לה", "מיאון", "דידיה", "נמי", "לא", "ליבטל", "גיטא", "דידיה", "דאיידי", "דמכרת", "ברמיזותיו", "וקריצותיו", "אזיל", "משבש", "ומייתי", "לה"]
def context108bp5 : List String := ["אמר", "רב", "יהודה", "אמר", "שמואל", "תברא", "מי", "ששנה", "זו", "לא", "שנה", "זו"]
abbrev feared2178 (tried failed : Bool) := !(tried && failed)
def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context108bp6.drop 1).take 1 = ["רבא"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((context108bp5.drop 1).take 2 = ["רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((context108bp5.drop 4).take 1 = ["שמואל"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 5 = ["הא", "כבר", "שבשא", "ולא", "אישבשא"]) ∧
    (feared2178 true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t f : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 1).take 4 = ["כבר", "שבשא", "ולא", "אישבשא"]) ∧
    (feared2178 t f = false ↔ t = true ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases f <;> decide

end Talmud.AlreadyTriedToSwayHer
