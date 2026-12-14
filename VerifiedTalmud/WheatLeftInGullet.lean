import VerifiedTalmud.Catalog
/-! 18b:11–12. The flags record that the cut left the upper rings intact and that it touched them. Rav Pappa and others report validity when something was left. He validates only a cut that reached the rings and disqualifies one that left a margin. -/
namespace Talmud.WheatLeftInGullet
open Catalog

def paragraph11 : List String := ["איבעיא", "להו", "פגע", "ונגע", "בהן", "דכתיב", "(מלכים", "א", "ב,", "כה)", "ויפגע", "בו", "וימת", "או", "דלמא", "פגע", "ולא", "נגע", "כדכתיב", "(בראשית", "לב,", "ב)", "ויפגעו", "בו", "מלאכי", "אלהים"]
def paragraph12 : List String := ["איתמר", "אמר", "רב", "פפא", "משמיה", "דרבא", "שייר", "בחיטי", "כשרה", "אמר", "רב", "אמימר", "בר", "מר", "ינוקא", "הוה", "קאימנא", "קמיה", "דר'", "חייא", "בריה", "דרב", "אויא", "ואמר", "לי", "שייר", "בחיטי", "כשרה", "א\"ל", "רבינא", "לרב", "אשי", "אמר", "לי", "רב", "שמן", "מסוברא", "איקלע", "מר", "זוטרא", "לאתרין", "ודרש", "שייר", "בחיטי", "כשרה", "מר", "בר", "רב", "אשי", "אמר", "פגע", "בחיטי", "כשרה", "שייר", "בחיטי", "טרפה"]

def words : List String := paragraph11 ++ paragraph12
abbrev firstView (left _touched : Bool) := left
abbrev marView (left touched : Bool) := touched && !left

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 29).take 1 = ["פפא"]) else
  if p = «rava» then decide ((words.drop 31).take 1 = ["דרבא"]) else
  if p = «rav-ashi» then decide ((words.drop 56).take 2 = ["לרב", "אשי"]) else
  if p = «mar-zutra» then decide ((words.drop 64).take 2 = ["מר", "זוטרא"]) else
  if p = «mar-b-rav-ashi» then decide ((words.drop 71).take 4 = ["מר", "בר", "רב", "אשי"]) else
  false

theorem textualCase (l t : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «mar-zutra» = true ∧
     inPassage «mar-b-rav-ashi» = true ∧
     (words.drop 32).take 3 = ["שייר", "בחיטי", "כשרה"]) ∧
    (firstView l t = true ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases t <;> decide

theorem consequence (l t : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «mar-zutra» = true ∧
     inPassage «mar-b-rav-ashi» = true ∧
     (words.drop 76).take 6 = ["פגע", "בחיטי", "כשרה", "שייר", "בחיטי", "טרפה"] ∧
     (words.drop 15).take 3 = ["פגע", "ולא", "נגע"]) ∧
    (marView l t ≠ firstView l t ↔ (l = true ∨ t = true)) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases t <;> decide

end Talmud.WheatLeftInGullet
