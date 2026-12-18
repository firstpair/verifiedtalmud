import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 64b:7. Beit Shammai allow only the first intercourse, Beit Hillel the whole night; the flags select Beit Hillel’s view and blood within that night. A girl who has seen menstrual blood while still in her father’s house; the flags mark having seen blood and still living in her father’s house. -/
namespace Talmud.BloodSeenWhileInHerFathersHouse
open Catalog

def words : List String := ["ראתה", "ועודה", "בבית", "אביה", "ב\"ש", "אומרים", "נותנין", "לה", "בעילת", "מצוה", "וב\"ה", "אומרים", "כל", "הלילה", "כולה:"]

abbrev attributed (hillelView sameNight : Bool) : Bool := sameNight && hillelView
abbrev caseApplies (sawBlood inFathersHouse : Bool) : Bool := sawBlood && inFathersHouse


def participant (p : Person) : Bool :=
  if p = «shammai» then decide ((words.drop 4).take 1 = ["ב\"ש"]) else
  if p = «hillel» then decide ((words.drop 10).take 1 = ["וב\"ה"]) else
  false

theorem textualCase (s h : Bool) :
    (participant «shammai» = true ∧
     participant «hillel» = true) ∧
    (((words.drop 10).take 5 = ["וב\"ה", "אומרים", "כל", "הלילה", "כולה:"]) ∧
    (attributed true true = true ∧ attributed false s = false ∧ attributed h false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases s <;> cases h <;> decide

theorem consequence (f b : Bool) :
    (participant «shammai» = true ∧
     participant «hillel» = true) ∧
    (((words.drop 0).take 4 = ["ראתה", "ועודה", "בבית", "אביה"]) ∧
    (caseApplies true true = true ∧ caseApplies false f = false ∧ caseApplies b false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases f <;> cases b <;> decide

end Talmud.BloodSeenWhileInHerFathersHouse
