import VerifiedTalmud.Catalog
/-! 19a:18. The first flag says the time for Shema is near, the second that the dead was an important person. Near the time of Shema an ordinary dead person is not taken out. Rav Yosef was an important person, for whom the rule is different. -/
namespace Talmud.ImportantPersonNearShema
open Catalog

def words : List String := ["נושאי", "המטה", "וחלופיהן:", "ת\"ר", "אין", "מוציאין", "את", "המת", "סמוך", "לק\"ש", "ואם", "התחילו", "אין", "מפסיקין", "איני", "והא", "רב", "יוסף", "אפקוהו", "סמוך", "לק\"ש", "אדם", "חשוב", "שאני:"]

abbrev mayTakeOut (nearShema important : Bool) : Bool := !nearShema || important
abbrev important (p : Person) : Bool := decide (p = «rav-yosef-b-chiyya»)

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 15).take 3 = ["והא", "רב", "יוסף"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 4).take 5 = ["אין", "מוציאין", "את", "המת", "סמוך"]) ∧
    (mayTakeOut true false = false ∧ mayTakeOut false i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 21).take 2 = ["אדם", "חשוב"]) ∧
    (mayTakeOut true (important «rav-yosef-b-chiyya») = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ImportantPersonNearShema
