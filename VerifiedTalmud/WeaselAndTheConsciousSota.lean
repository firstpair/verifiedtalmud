import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 9b:5–6. The flags mark an entity with awareness that can be asked and an uncertainty of contact. A weasel cannot be asked, so its uncertain contact leaves the loaves pure. The flags mark an uncertainty about venom and that the matter is water left uncovered. Doubtful uncovered water is forbidden, since the danger rule is not the impurity rule of sota. -/
namespace Talmud.WeaselAndTheConsciousSota
open Catalog

def paragraph5 : List String := ["מתיב", "רב", "שימי", "שרץ", "בפי", "חולדה", "וחולדה", "מהלכת", "על", "גבי", "ככרות", "של", "תרומה", "ספק", "נגע", "ספק", "לא", "נגע", "ספיקו", "טהור", "ואילו", "ספק", "מים", "מגולין", "אסורין"]
def paragraph6 : List String := ["התם", "נמי", "הלכתא", "גמירי", "לה", "מסוטה", "מה", "סוטה", "דבר", "שיש", "בה", "דעת", "לישאל", "אף", "הכא", "נמי", "דבר", "שיש", "בו", "דעת", "לישאל"]

def words : List String := paragraph5 ++ paragraph6
abbrev uncertainImpure (canBeAsked uncertainty : Bool) : Bool := canBeAsked && uncertainty
abbrev exposedWaterForbidden (uncertainVenom isWater : Bool) : Bool := uncertainVenom && isWater


def participant (p : Person) : Bool :=
  if p = «rav-shimi-chullin-9b» then decide ((paragraph5.drop 1).take 2 = ["רב", "שימי"]) else
  false

theorem textualCase (a u : Bool) :
    (participant «rav-shimi-chullin-9b» = true) ∧
    (((words.drop 13).take 7 = ["ספק", "נגע", "ספק", "לא", "נגע", "ספיקו", "טהור"]) ∧
    (uncertainImpure a u = true ↔ a = true ∧ u = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> cases u <;> decide

theorem consequence (v w : Bool) :
    (participant «rav-shimi-chullin-9b» = true) ∧
    (((words.drop 20).take 5 = ["ואילו", "ספק", "מים", "מגולין", "אסורין"]) ∧
    (exposedWaterForbidden v w = true ↔ v = true ∧ w = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases v <;> cases w <;> decide

end Talmud.WeaselAndTheConsciousSota
