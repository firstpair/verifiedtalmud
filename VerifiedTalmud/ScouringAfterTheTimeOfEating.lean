import VerifiedTalmud.Catalog
/-! 97a:6–7. The first flag marks the end of the time for eating the offering, the second that sacred meat was cooked in it. One verse requires scouring and rinsing, the other lets every male priest eat. Before the time ends the vessel may still be used; after it the vessel is scoured. -/
namespace Talmud.ScouringAfterTheTimeOfEating
open Catalog

def paragraph6 : List String := ["וחכ\"א", "עד", "זמן", "אכילה", "כו':", "מאי", "קאמר", "אמר", "ר\"נ", "אמר", "רבה", "בר", "אבוה", "ממתין", "לה", "עד", "זמן", "אכילה", "והדר", "עביד", "לה", "מריקה", "ושטיפה"]
def paragraph7 : List String := ["מנהני", "מילי", "א\"ר", "יוחנן", "משום", "אבא", "יוסי", "בן", "אבא", "כתיב", "(ויקרא", "ו,", "כא)", "ומורק", "ושוטף", "וכתיב", "(ויקרא", "ו,", "כב)", "כל", "זכר", "בכהנים", "יאכל", "הא", "כיצד", "ממתין", "לה", "עד", "זמן", "אכילה", "והדר", "עביד", "לה", "מריקה", "ושטיפה:"]

def words : List String := paragraph6 ++ paragraph7
abbrev scourNow (eatingTimeOver cookedSacred : Bool) := eatingTimeOver && cookedSacred

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-avuha» then decide ((words.drop 10).take 4 = ["רבה", "בר", "אבוה", "ממתין"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 26).take 4 = ["יוחנן", "משום", "אבא", "יוסי"]) else
  false

theorem textualCase (o c : Bool) :
    (inPassage «rabbah-b-avuha» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 13).take 5 = ["ממתין", "לה", "עד", "זמן", "אכילה"]) ∧
    (scourNow o c = true ↔ (o = true ∧ c = true)) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases c <;> decide

theorem consequence  :
    (inPassage «rabbah-b-avuha» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 42).take 6 = ["כל", "זכר", "בכהנים", "יאכל", "הא", "כיצד"]) ∧
    (scourNow false true = false ∧ scourNow true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ScouringAfterTheTimeOfEating
