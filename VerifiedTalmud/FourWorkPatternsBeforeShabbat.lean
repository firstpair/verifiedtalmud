import VerifiedTalmud.Catalog
/-! 50b:4. The coordinates record diligence and reward. Weekday labor determines the former and refraining on the eve determines the latter. Use the reported absence of work in both periods, with no extra motive requirement in the classification. -/
namespace Talmud.FourWorkPatternsBeforeShabbat
open Catalog

def words : List String := ["ת\"ר", "יש", "זריז", "ונשכר", "ויש", "זריז", "ונפסד", "יש", "שפל", "ונשכר", "ויש", "שפל", "ונפסד", "זריז", "ונשכר", "דעביד", "כולי", "שבתא", "ולא", "עביד", "במעלי", "שבתא", "זריז", "ונפסד", "דעביד", "כולי", "שבתא", "ועביד", "במעלי", "שבתא", "שפל", "ונשכר", "דלא", "עביד", "כולי", "שבתא", "ולא", "עביד", "במעלי", "שבתא", "שפל", "ונפסד", "דלא", "עביד", "כולי", "שבתא", "ועביד", "במעלי", "שבתא", "אמר", "רבא", "הני", "נשי", "דמחוזא", "אע\"ג", "דלא", "עבדן", "עבידתא", "במעלי", "שבתא", "משום", "מפנקותא", "הוא", "דהא", "כל", "יומא", "נמי", "לא", "קא", "עבדן", "אפילו", "הכי", "שפל", "ונשכר", "קרינן", "להו"]

abbrev classify (weekday eve : Bool) := (weekday, !eve)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 49).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (w e d r : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 13).take 9 = ["זריז", "ונשכר", "דעביד", "כולי", "שבתא", "ולא", "עביד", "במעלי", "שבתא"] ∧
     (words.drop 40).take 9 = ["שפל", "ונפסד", "דלא", "עביד", "כולי", "שבתא", "ועביד", "במעלי", "שבתא"]) ∧
    ((classify w e = (d,r)) ↔ (w = d ∧ e = !r)) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases e <;> cases d <;> cases r <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 49).take 5 = ["אמר", "רבא", "הני", "נשי", "דמחוזא"] ∧
     (words.drop 70).take 6 = ["אפילו", "הכי", "שפל", "ונשכר", "קרינן", "להו"]) ∧
    (classify false false = (false,true) ∧ (classify false false).2 = (classify true false).2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FourWorkPatternsBeforeShabbat
