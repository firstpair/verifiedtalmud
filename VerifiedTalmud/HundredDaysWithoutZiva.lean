import VerifiedTalmud.Catalog
/-! 38a:13–14. Two days out of time, seven of menstruation, two after, eighty days after a girl’s birth, seven of menstruation and two after: one hundred. That the womb can open without blood; on the opposing view an opening always shows blood. The flags mark that view and blood actually seen. -/
namespace Talmud.HundredDaysWithoutZiva
open Catalog

def paragraph13 : List String := ["ת\"ר", "יש", "רואה", "מאה", "יום", "ואין", "זיבה", "עולה", "בהן", "כיצד", "שנים", "בלא", "עת", "ושבעה", "נדה", "ושנים", "של", "אחר", "הנדה", "ושמונים", "של", "נקבה", "ושבעה", "נדה", "ושנים", "של", "אחר", "הנדה"]
def paragraph14 : List String := ["מאי", "קמ\"ל", "לאפוקי", "ממ\"ד", "אי", "אפשר", "לפתיחת", "הקבר", "בלא", "דם", "קמ\"ל", "דאפשר", "לפתיחת", "הקבר", "בלא", "דם"]

def words : List String := paragraph13 ++ paragraph14
abbrev days : List Nat := [2, 7, 2, 80, 7, 2]
abbrev bloodAtOpening (possibleWithout sawBlood : Bool) : Bool := sawBlood || !possibleWithout

theorem textualCase  :
    ((words.drop 1).take 8 = ["יש", "רואה", "מאה", "יום", "ואין", "זיבה", "עולה", "בהן"]) ∧
    (days.foldl (· + ·) 0 = 100 ∧ days.length = 6) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 39).take 5 = ["דאפשר", "לפתיחת", "הקבר", "בלא", "דם"]) ∧
    (bloodAtOpening true false = false ∧ bloodAtOpening false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HundredDaysWithoutZiva
