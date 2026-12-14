import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 10b:2–3. The flag records that the shirt has dried. While it is visibly wet, onlookers understand why it lies there. A true flag marks decorations at the side. -/
namespace Talmud.WetShirtOnSukka
open Catalog

def paragraph2 : List String := ["אתמר", "נויי", "סוכה", "אין", "ממעטין", "בסוכה", "אמר", "רב", "אשי", "ומן", "הצד", "ממעטין"]
def paragraph3 : List String := ["מנימין", "עבדיה", "דרב", "אשי", "איטמישא", "ליה", "כתונתא", "במיא", "ואשתטחא", "אמטללתא", "אמר", "ליה", "רב", "אשי", "דלייה", "דלא", "לימרו", "קא", "מסככי", "בדבר", "המקבל", "טומאה", "והא", "קא", "חזו", "ליה", "דרטיבא", "לכי", "יבשה", "קאמינא", "לך"]

def words : List String := paragraph2 ++ paragraph3
abbrev mustRemove (dry : Bool) := dry
abbrev reduces (atSide : Bool) := atSide

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 7).take 2 = ["רב", "אשי"]) else
  if p = «minyamin-slave-of-rav-ashi» then decide ((words.drop 12).take 2 = ["מנימין", "עבדיה"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «minyamin-slave-of-rav-ashi» = true ∧
     (words.drop 26).take 8 = ["דלייה", "דלא", "לימרו", "קא", "מסככי", "בדבר", "המקבל", "טומאה"] ∧
     (words.drop 39).take 4 = ["לכי", "יבשה", "קאמינא", "לך"]) ∧
    (mustRemove d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «minyamin-slave-of-rav-ashi» = true ∧
     (words.drop 1).take 5 = ["נויי", "סוכה", "אין", "ממעטין", "בסוכה"] ∧
     (words.drop 9).take 3 = ["ומן", "הצד", "ממעטין"]) ∧
    (reduces s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.WetShirtOnSukka
