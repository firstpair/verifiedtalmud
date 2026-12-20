import VerifiedTalmud.Catalog
/-! 62b:3. Within the alternatives under consideration it is the Paschal offering brought in impurity that supplies the permission to eat impure meat. Bringing an offering in impurity alone overpredicts this exception. Compare seeking an exception solely through impure people with finding one for meat through the purpose of this offering. Track whether a switch from meat is still needed in this pair of explanations. -/
namespace Talmud.OneReferentForImpurity
open Catalog

def words : List String := ["ואיבעית", "אימא", "כולה", "בטומאת", "בשר", "והיכא", "הותרה", "בטומאת", "פסח", "דתנן", "פסח", "הבא", "בטומאה", "נאכל", "בטומאה", "שלא", "בא", "מתחילתו", "אלא", "לאכילה"]
def context62bp2 : List String := ["רישא", "בטומאת", "בשר", "סיפא", "בטומאת", "גברי", "אין", "שם", "טומאה", "קפריך"]
def context62bp1 : List String := ["בטומאת", "בשר", "היכא", "הותרה", "אלא", "פשיטא", "בטומאת", "גברי", "והיכא", "הותרה", "מכללה", "בציבור"]


def exceptionForMeat (paschal broughtImpure : Bool) := paschal && broughtImpure
def needSwitch (seekException p i : Bool) := seekException && !exceptionForMeat p i

theorem edibleOffering (p i : Bool) :
    ((context62bp1.drop 8).take 4 = ["והיכא", "הותרה", "מכללה", "בציבור"] ∧
     (words.drop 10).take 5 = ["פסח", "הבא", "בטומאה", "נאכל", "בטומאה"]) ∧
    (exceptionForMeat p i ≠ i ↔ p = false ∧ i = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases i <;> decide

theorem unifiedReading (s p i : Bool) :
    ((context62bp2.drop 0).take 6 = ["רישא", "בטומאת", "בשר", "סיפא", "בטומאת", "גברי"] ∧
     (words.drop 2).take 3 = ["כולה", "בטומאת", "בשר"] ∧
     (words.drop 15).take 5 = ["שלא", "בא", "מתחילתו", "אלא", "לאכילה"]) ∧
    (needSwitch s false i ≠ needSwitch s p i ↔ s = true ∧ p = true ∧ i = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases p <;> cases i <;> decide

end Talmud.OneReferentForImpurity
