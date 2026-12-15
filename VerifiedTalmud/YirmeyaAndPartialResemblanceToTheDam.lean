import VerifiedTalmud.Catalog
/-! 7a:14–15. Follow Yirmeya’s attribution and compare the baraita with Shimon on the marginal case. Use the aligned explanation of partial agreement. Sufficient resemblance represents the stricter requirement. -/
namespace Talmud.YirmeyaAndPartialResemblanceToTheDam
open Catalog

def paragraph14 : List String := ["וא\"ר", "ירמיה", "דאיעבר", "מקלוט", "בן", "פרה", "ואליבא", "דרבי", "שמעון", "קאמר", "וקאמר", "אבל", "אתה", "אוכל", "הבא", "בסימן", "אחד"]
def paragraph15 : List String := ["האי", "תנא", "סבר", "לה", "כוותיה", "בחדא", "ופליג", "עליה", "בחדא"]

def words : List String := paragraph14 ++ paragraph15
abbrev explanation := («rabbi-yirmeyah», «shimon-bar-yochai»)
abbrev allowed (strict someSign sufficientResemblance : Bool) := sufficientResemblance || (someSign && !strict)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 0).take 2 = ["וא\"ר", "ירמיה"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 7).take 2 = ["דרבי", "שמעון"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 2 = ["וא\"ר", "ירמיה"] ∧
     (words.drop 6).take 4 = ["ואליבא", "דרבי", "שמעון", "קאמר"] ∧
     (words.drop 11).take 6 = ["אבל", "אתה", "אוכל", "הבא", "בסימן", "אחד"]) ∧
    (explanation = («rabbi-yirmeyah», «shimon-bar-yochai») ∧ allowed false s false = s ∧ allowed true s false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s h : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 17).take 9 = ["האי", "תנא", "סבר", "לה", "כוותיה", "בחדא", "ופליג", "עליה", "בחדא"]) ∧
    (allowed false s h ≠ allowed true s h ↔ s = true ∧ h = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases h <;> decide

end Talmud.YirmeyaAndPartialResemblanceToTheDam
