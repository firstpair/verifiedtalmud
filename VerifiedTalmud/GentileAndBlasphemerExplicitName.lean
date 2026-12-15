import VerifiedTalmud.Catalog
/-! 55b:14–15. The first flag marks offense, the second disgrace. A gentile who lay with an animal brings offense without disgrace, and the animal is still stoned. The first flag marks pronouncing the Name explicitly, the second a substitute. He is liable only when he pronounces the Name. -/
namespace Talmud.GentileAndBlasphemerExplicitName
open Catalog

def paragraph14 : List String := ["לא", "סיפא", "תקלה", "וקלון", "רישא", "תקלה", "בלא", "קלון", "והיכי", "דמי", "עובד", "כוכבים", "הבא", "על", "הבהמה", "וכדבעו", "מיניה", "מרב", "ששת:"]
def paragraph15 : List String := ["מתני׳", "המגדף", "אינו", "חייב", "עד", "שיפרש", "השם", "א\"ר", "יהושע", "בן", "קרחה"]

def words : List String := paragraph14 ++ paragraph15
abbrev animalStoned (offense disgrace : Bool) : Bool := offense || disgrace
abbrev blasphemerLiable (explicitName substitute : Bool) : Bool := explicitName && !substitute

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-korha» then decide ((words.drop 26).take 4 = ["א\"ר", "יהושע", "בן", "קרחה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehoshua-b-korha» = true ∧
     (words.drop 4).take 4 = ["רישא", "תקלה", "בלא", "קלון"]) ∧
    (animalStoned true false = true ∧ animalStoned false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yehoshua-b-korha» = true ∧
     (words.drop 20).take 6 = ["המגדף", "אינו", "חייב", "עד", "שיפרש", "השם"]) ∧
    (blasphemerLiable false s = false ∧ blasphemerLiable true false = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.GentileAndBlasphemerExplicitName
