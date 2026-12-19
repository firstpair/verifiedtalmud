import VerifiedTalmud.Catalog
/-! 37b:5–6. Treat discovery as establishing responsibility under all other requirements. Compare the rejected suggestion that the heifer releases the perpetrator with the reading that it does not. Under the baraita’s reading, the rite for an unknown perpetrator does not by itself remove accountability once identity and liability are established. -/
namespace Talmud.TheHeiferAndTheLaterDiscovery
open Catalog

def paragraph5 : List String := ["(במדבר", "לה,", "לג)", "ולארץ", "לא", "יכופר", "לדם", "אשר", "שופך", "בה", "כי", "אם", "בדם", "שופכו", "למה", "לי"]
def paragraph6 : List String := ["מבעי", "ליה", "לכדתניא", "מנין", "שאם", "נתערפה", "עגלה", "ואח\"כ", "נמצא", "ההורג", "מנין", "שאין", "פוטרין", "אותו", "שנאמר", "ולארץ", "לא", "יכופר", "לדם", "אשר", "שופך", "בה", "וגו'"]

def words : List String := paragraph5 ++ paragraph6
def remains (established completed release : Bool) := established && !(completed && release)

theorem textualCase (established done : Bool) :
    ((words.drop 3).take 13 = ["ולארץ", "לא", "יכופר", "לדם", "אשר", "שופך", "בה", "כי", "אם", "בדם", "שופכו", "למה", "לי"] ∧
     (words.drop 20).take 6 = ["שאם", "נתערפה", "עגלה", "ואח\"כ", "נמצא", "ההורג"]) ∧
    (remains established done true ≠ remains established done false ↔ established = true ∧ done = true) := by
  refine ⟨by decide, ?_⟩
  cases established <;> cases done <;> decide

theorem consequence (found : Bool) :
    ((words.drop 26).take 4 = ["מנין", "שאין", "פוטרין", "אותו"] ∧
     (words.drop 30).take 9 = ["שנאמר", "ולארץ", "לא", "יכופר", "לדם", "אשר", "שופך", "בה", "וגו'"]) ∧
    (remains found true false = remains found false false ∧ (remains found true false = true ↔ found = true)) := by
  refine ⟨by decide, ?_⟩
  cases found <;> decide

end Talmud.TheHeiferAndTheLaterDiscovery
