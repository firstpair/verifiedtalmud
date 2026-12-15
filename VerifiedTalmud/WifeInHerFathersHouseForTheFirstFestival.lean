import VerifiedTalmud.Catalog
/-! 87a:1–2. Code 0 is the husband’s lamb, 1 the father’s. Living in her husband’s house she eats from his; at her father’s house for the first Festival she eats wherever she wishes. Not without a prior stipulation; the flags mark the stipulation and joint ownership. -/
namespace Talmud.WifeInHerFathersHouseForTheFirstFestival
open Catalog

def paragraph1 : List String := ["מתני׳", "האשה", "בזמן", "שהיא", "בבית", "בעלה", "שחט", "עליה", "בעלה", "ושחט", "עליה", "אביה", "תאכל", "משל", "בעלה", "הלכה", "רגל", "ראשון", "לעשות", "בבית", "אביה", "שחט", "עליה", "אביה", "ושחט", "עליה", "בעלה", "תאכל", "במקום", "שהיא", "רוצה"]
def paragraph2 : List String := ["יתום", "ששחטו", "עליו", "אפוטרופסין", "יאכל", "במקום", "שהוא", "רוצה", "עבד", "של", "שני", "שותפין", "לא", "יאכל", "משל", "שניהן", "מי", "שחציו", "עבד", "וחציו", "בן", "חורין", "לא", "יאכל", "משל", "רבו:"]

def words : List String := paragraph1 ++ paragraph2
abbrev eatsFrom (firstFestivalAtFather : Bool) (choice : Nat) : Nat := if firstFestivalAtFather then choice else 0
abbrev jointSlaveEats (stipulated : Bool) (twoOwners : Bool) : Bool := stipulated || !twoOwners

theorem textualCase  :
    ((words.drop 27).take 4 = ["תאכל", "במקום", "שהיא", "רוצה"]) ∧
    (eatsFrom false 1 = 0 ∧ eatsFrom true 1 = 1 ∧ eatsFrom true 0 = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Bool) :
    ((words.drop 39).take 8 = ["עבד", "של", "שני", "שותפין", "לא", "יאכל", "משל", "שניהן"]) ∧
    (jointSlaveEats false true = false ∧ jointSlaveEats true t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.WifeInHerFathersHouseForTheFirstFestival
