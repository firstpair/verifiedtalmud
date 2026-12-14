import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 47a:5. The first flag records that animals grazing in the field commonly have such a lobe, as Rav Huna Mar bar Avya reports; without that, Rav Ashi’s inclination stands. He is identified with the catalog’s Rav Huna bar Avya, Mar being a title. The second flag marks a lobe on the inner face of the lung, toward the heart; the leniency applies only there. -/
namespace Talmud.RoseLobeBetweenTheSides
open Catalog

def words : List String := ["ההוא", "ביני", "ביני", "דאתא", "לקמיה", "דרב", "אשי", "סבר", "רב", "אשי", "למיטרפה", "א\"ל", "רב", "הונא", "מר", "בר", "אויא", "כל", "הני", "חיוי", "ברייתא", "הכי", "אית", "להו", "וקרו", "לה", "טבחי", "עינוניתא", "דוורדא", "והני", "מילי", "מגואי"]

abbrev extraLobeValid (commonInField onInnerFace : Bool) : Bool := commonInField && onInnerFace

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 7).take 4 = ["סבר", "רב", "אשי", "למיטרפה"]) else
  if p = «rav-huna-b-avya» then decide ((words.drop 12).take 5 = ["רב", "הונא", "מר", "בר", "אויא"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rav-huna-b-avya» = true ∧
     (words.drop 17).take 7 = ["כל", "הני", "חיוי", "ברייתא", "הכי", "אית", "להו"]) ∧
    (extraLobeValid true true = true ∧ extraLobeValid false i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rav-huna-b-avya» = true ∧
     (words.drop 29).take 3 = ["והני", "מילי", "מגואי"]) ∧
    (extraLobeValid c false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.RoseLobeBetweenTheSides
