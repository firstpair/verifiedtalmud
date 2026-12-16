import VerifiedTalmud.Catalog
/-! 8b:11. Dostai imagines the springs at the destination and a traveler who finds bathing sufficient reason to ascend. Both are needed for this particular concern. Their absence removes this specific rival motive whether or not the traveler values bathing. Other possible motives are outside the argument. -/
namespace Talmud.DostaisCounterfactualAboutTheSprings
open Catalog

def words : List String := ["כיוצא", "בו", "אמר", "ר'", "דוסתאי", "בר'", "ינאי", "מפני", "מה", "אין", "חמי", "טבריא", "בירושלים", "כדי", "שלא", "יהו", "עולי", "רגלים", "אומרים", "אלמלא", "לא", "עלינו", "אלא", "לרחוץ", "בחמי", "טבריא", "דיינו", "ונמצאת", "עלייה", "שלא", "לשמה:"]

abbrev rival141 (nearby sufficientAlone : Bool) := nearby && sufficientAlone

def inPassage (p : Person) : Bool :=
  if p = «rabbi-dostai-b-r-yannai» then decide ((words.drop 3).take 4 = ["ר'", "דוסתאי", "בר'", "ינאי"]) else
  false

theorem textualCase (l s : Bool) :
    (inPassage «rabbi-dostai-b-r-yannai» = true ∧
     (words.drop 7).take 6 = ["מפני", "מה", "אין", "חמי", "טבריא", "בירושלים"] ∧
     (words.drop 19).take 8 = ["אלמלא", "לא", "עלינו", "אלא", "לרחוץ", "בחמי", "טבריא", "דיינו"]) ∧
    (rival141 l s = true ↔ l = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-dostai-b-r-yannai» = true ∧
     (words.drop 27).take 4 = ["ונמצאת", "עלייה", "שלא", "לשמה:"]) ∧
    (rival141 false s = false ∧ rival141 true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.DostaisCounterfactualAboutTheSprings
