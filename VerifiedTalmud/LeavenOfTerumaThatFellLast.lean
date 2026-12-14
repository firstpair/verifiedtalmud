import VerifiedTalmud.Catalog
/-! 26b:12. The flags mark Rabbi Eliezer’s view and that the teruma leaven fell last. He follows the last. The same flags. On their view the dough is never forbidden, whichever fell first or last. -/
namespace Talmud.LeavenOfTerumaThatFellLast
open Catalog

def words : List String := ["הי", "רבי", "אליעזר", "אילימא", "רבי", "אליעזר", "דשאור", "דתנן", "שאור", "של", "חולין", "ושל", "תרומה", "שנפלו", "לתוך", "עיסה", "ואין", "בזה", "כדי", "להחמיץ", "ואין", "בזה", "כדי", "להחמיץ", "ונצטרפו", "וחמצו", "רבי", "אליעזר", "אומר", "אחר", "אחרון", "אני", "בא", "וחכמים", "אומרים", "בין", "שנפל", "איסור", "לכתחלה", "ובין", "שנפל", "איסור", "לבסוף", "לעולם", "אינו", "אוסר"]

abbrev forbidden (eliezerView lastWasTeruma : Bool) : Bool := eliezerView && lastWasTeruma

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 26).take 4 = ["רבי", "אליעזר", "אומר", "אחר"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 29).take 4 = ["אחר", "אחרון", "אני", "בא"]) ∧
    (forbidden true true = true ∧ forbidden true false = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (e l : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 43).take 3 = ["לעולם", "אינו", "אוסר"]) ∧
    (forbidden false l = false ∧ (forbidden e l = true → e = true ∧ l = true)) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases l <;> decide

end Talmud.LeavenOfTerumaThatFellLast
