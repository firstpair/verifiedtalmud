import VerifiedTalmud.Catalog
/-! 90a:5. Model Rabbi Akiva’s reason by the sanctity of the measure and Rabbi Yose’s by displacement. The examples pair the two properties. Test independent hypothetical combinations, without claiming the passage attests a case where the properties diverge. -/
namespace Talmud.AkivaOverflowGrounds
open Catalog

def words : List String := ["רבי", "עקיבא", "אומר", "מדת", "הלח", "קדש", "לפיכך", "בירוציהן", "קדש", "מדת", "היבש", "חול", "לפיכך", "בירוציהן", "חול", "רבי", "יוסי", "אומר", "לא", "משום", "זה", "אלא", "שהלח", "נעקר", "והיבש", "אינו", "נעקר:"]

abbrev sacredOverflow (view : Person) (holy displaced : Bool) := if view = «rabbi-akiva» then holy else displaced

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 1).take 1 = ["עקיבא"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 16).take 1 = ["יוסי"]) else
  false

theorem textualCase (h d : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 3).take 6 = ["מדת", "הלח", "קדש", "לפיכך", "בירוציהן", "קדש"] ∧
     (words.drop 22).take 5 = ["שהלח", "נעקר", "והיבש", "אינו", "נעקר:"]) ∧
    (sacredOverflow «rabbi-akiva» h d = sacredOverflow «rabbi-yose-b-chalafta» h d ↔ h = d) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases d <;> decide

theorem consequence (h d : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 9).take 6 = ["מדת", "היבש", "חול", "לפיכך", "בירוציהן", "חול"] ∧
     (words.drop 15).take 6 = ["רבי", "יוסי", "אומר", "לא", "משום", "זה"]) ∧
    ((sacredOverflow «rabbi-akiva» h d = true ∧ sacredOverflow «rabbi-yose-b-chalafta» h d = false) ↔ h = true ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases d <;> decide

end Talmud.AkivaOverflowGrounds
