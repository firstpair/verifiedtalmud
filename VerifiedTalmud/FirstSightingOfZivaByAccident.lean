import VerifiedTalmud.Catalog
/-! 35a:6–8. Sightings are numbered; the flag marks a discharge caused by circumstances beyond his control. Rav Huna compares the first sighting to semen, which imparts impurity even then. The Gemara reads the latter clause as examining him for impurity: an accidental second sighting does not count, a spontaneous one does. -/
namespace Talmud.FirstSightingOfZivaByAccident
open Catalog

def paragraph6 : List String := ["א\"ר", "הונא", "ראייה", "ראשונה", "של", "זב", "מטמאה", "באונס", "שנאמר", "(ויקרא", "טו,", "לב)", "זאת", "תורת", "הזב", "ואשר", "תצא", "ממנו", "שכבת", "זרע", "מה", "שכבת", "זרע", "מטמא", "באונס", "אף", "ראייה", "ראשונה", "של", "זב", "מטמאה", "באונס"]
def paragraph7 : List String := ["תא", "שמע", "ראה", "ראייה", "ראשונה", "בודקין", "אותו", "מאי", "לאו", "לטומאה", "לא", "לקרבן"]
def paragraph8 : List String := ["ת\"ש", "בשניה", "בודקין", "אותו", "למאי", "אילימא", "לקרבן", "אבל", "לטומאה", "לא", "אקרי", "כאן", "מבשרו", "ולא", "מחמת", "אונסו", "אלא", "לאו", "לטומאה", "ומדסיפא", "לטומאה", "רישא", "נמי", "לטומאה"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev counts (sighting : Nat) (accident : Bool) : Bool := sighting == 1 || !accident

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 1).take 1 = ["הונא"]) else
  false

theorem textualCase  :
    (inPassage «rav-huna» = true ∧
     (words.drop 2).take 6 = ["ראייה", "ראשונה", "של", "זב", "מטמאה", "באונס"]) ∧
    (counts 1 true = true ∧ counts 1 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-huna» = true ∧
     (words.drop 45).take 3 = ["בשניה", "בודקין", "אותו"]) ∧
    (counts 2 true = false ∧ counts 2 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FirstSightingOfZivaByAccident
