import VerifiedTalmud.Catalog
/-! 110b:1. Ameimar introduces this quotation on 110a as a report from the chief of the witches. After the wishes about spices and saffron, the speaker recalls favor before entry. Each pair records entry and continuing favor. In the speaker’s account the favor has cooled by the time of entry. The model records the contrast in the words without attributing efficacy to the formula. -/
namespace Talmud.TwoMomentsInTheReportedFormula
open Catalog

def words : List String := ["איבדור", "תבלונייכי", "פרחא", "זיקא", "למוריקא", "חדתא", "דנקטיתו", "נשים", "כשפניות", "אדחנני", "וחננכי", "לא", "אתיתי", "לגו", "השתא", "דאתיתי", "לגו", "קרחנני", "וחננכי"]

abbrev speech794 := [(false,true),(true,false)]

def inPassage (p : Person) : Bool :=
  if p = «amemar» then decide ((words.drop 0).take 2 = ["איבדור", "תבלונייכי"]) else
  false

theorem textualCase  :
    (inPassage «amemar» = true ∧
     (words.drop 0).take 9 = ["איבדור", "תבלונייכי", "פרחא", "זיקא", "למוריקא", "חדתא", "דנקטיתו", "נשים", "כשפניות"] ∧
     (words.drop 9).take 5 = ["אדחנני", "וחננכי", "לא", "אתיתי", "לגו"]) ∧
    (speech794.head? = some (false,true)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e f : Bool) :
    (inPassage «amemar» = true ∧
     (words.drop 14).take 5 = ["השתא", "דאתיתי", "לגו", "קרחנני", "וחננכי"]) ∧
    ((e,f) ∈ speech794 ↔ e ≠ f) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases f <;> decide

end Talmud.TwoMomentsInTheReportedFormula
