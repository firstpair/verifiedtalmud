import VerifiedTalmud.Catalog
/-! 45a:14–15. Ezekiel’s address to priests and the possible extension of the bird-offering exception. -/
namespace Talmud.PriestsAndPinchedBirds
open Catalog

def paragraph14 : List String := ["(יחזקאל", "מד,", "לא)", "וכל", "נבלה", "וטרפה", "מן", "העוף", "ומן", "הבהמה", "לא", "יאכלו", "הכהנים", "כהנים", "הוא", "דלא", "יאכלו", "הא", "ישראל", "אכלי", "א\"ר", "יוחנן", "פרשה", "זו", "אליהו", "עתיד", "לדורשה"]
def paragraph15 : List String := ["רבינא", "אמר", "כהנים", "איצטריך", "ליה", "ס\"ד", "אמינא", "הואיל", "ואשתרי", "מליקה", "לגבייהו", "תשתרי", "נמי", "נבילה", "וטרפה", "קמ\"ל"]

def words : List String := paragraph14 ++ paragraph15
def exceptionApplies (priest sacrificialPinching : Bool) := priest && sacrificialPinching

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 20).take 2 = ["א\"ר", "יוחנן"]) else
  if p = «elijah» then decide ((words.drop 24).take 1 = ["אליהו"]) else
  if p = «ravina-(i)» then decide ((words.drop 27).take 2 = ["רבינא", "אמר"]) else
  false

theorem textualCase (priest : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «elijah» = true ∧
     (words.drop 10).take 3 = ["לא", "יאכלו", "הכהנים"] ∧
     (words.drop 17).take 3 = ["הא", "ישראל", "אכלי"] ∧
     (words.drop 22).take 5 = ["פרשה", "זו", "אליהו", "עתיד", "לדורשה"]) ∧
    (exceptionApplies priest false = false) := by
  refine ⟨by decide, ?_⟩
  cases priest <;> decide

theorem consequence (p m : Bool) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 34).take 4 = ["הואיל", "ואשתרי", "מליקה", "לגבייהו"] ∧
     (words.drop 38).take 5 = ["תשתרי", "נמי", "נבילה", "וטרפה", "קמ\"ל"]) ∧
    (exceptionApplies p m = true ↔ p = true ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases m <;> decide

end Talmud.PriestsAndPinchedBirds
