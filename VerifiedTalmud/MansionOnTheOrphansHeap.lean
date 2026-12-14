import VerifiedTalmud.Catalog
/-! 21a:9. The first flag says the property is usually rented, the second that the owner loses by the occupation. Karmanians used to live there and pay the orphans a little, so it stood for rent. No: Rav Naḥman’s ruling rests on the plot being rented out; a squatter where neither holds is exempt. -/
namespace Talmud.MansionOnTheOrphansHeap
open Catalog

def words : List String := ["ההוא", "גברא", "דבנה", "אפדנא", "אקילקלתא", "דיתמי", "אגביה", "רב", "נחמן", "לאפדניה", "מיניה", "לימא", "קסבר", "רב", "נחמן", "הדר", "בחצר", "חבירו", "שלא", "מדעתו", "צריך", "להעלות", "לו", "שכר", "ההוא", "מעיקרא", "קרמנאי", "הוו", "דיירי", "ביה", "ויהבי", "להו", "ליתמי", "דבר", "מועט", "א\"ל", "זיל", "פייסינהו", "ליתמי", "ולא", "אשגח", "אגביה", "רב", "נחמן", "לאפדניה", "מיניה:"]

abbrev mustPay (standsForRent ownerLoses : Bool) : Bool := standsForRent || ownerLoses

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 7).take 2 = ["רב", "נחמן"]) else
  false

theorem textualCase  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 26).take 9 = ["קרמנאי", "הוו", "דיירי", "ביה", "ויהבי", "להו", "ליתמי", "דבר", "מועט"]) ∧
    (mustPay true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 6).take 5 = ["אגביה", "רב", "נחמן", "לאפדניה", "מיניה"]) ∧
    (mustPay a b = false ↔ (a = false ∧ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.MansionOnTheOrphansHeap
