import VerifiedTalmud.Catalog
/-! 50b:7. The first flag marks support for the daughters collected from movable property, the second Rav Naḥman’s ruling that movables are not liable. Both make the judges reverse. Rav Ḥana bar Bizna collected there, as the judges of Neharde’a ruled. -/
namespace Talmud.JudgesOfNehardeaAndTheirHouses
open Catalog

def words : List String := ["הוה", "עובדא", "בנהרדעא", "ודון", "דייני", "דנהרדעא", "בפומבדיתא", "ואגבי", "רב", "חנא", "בר", "ביזנא", "אמר", "להו", "רב", "נחמן", "זילו", "אהדרו", "ואי", "לא", "מגבינא", "לכו", "לאפדנייכו", "מינייכו"]

abbrev mustReverse (fromMovables : Bool) (followsRavNahman : Bool) : Bool := fromMovables && followsRavNahman
abbrev collector (p : Person) : Bool := decide (p = «rabbi-chana-b-bizna»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chana-b-bizna» then decide ((words.drop 7).take 5 = ["ואגבי", "רב", "חנא", "בר", "ביזנא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 12).take 4 = ["אמר", "להו", "רב", "נחמן"]) else
  false

theorem textualCase (m r : Bool) :
    (inPassage «rabbi-chana-b-bizna» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 16).take 8 = ["זילו", "אהדרו", "ואי", "לא", "מגבינא", "לכו", "לאפדנייכו", "מינייכו"]) ∧
    (mustReverse m r = true ↔ (m = true ∧ r = true)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases r <;> decide

theorem consequence  :
    (inPassage «rabbi-chana-b-bizna» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 3).take 9 = ["ודון", "דייני", "דנהרדעא", "בפומבדיתא", "ואגבי", "רב", "חנא", "בר", "ביזנא"]) ∧
    (collector «rabbi-chana-b-bizna» = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JudgesOfNehardeaAndTheirHouses
