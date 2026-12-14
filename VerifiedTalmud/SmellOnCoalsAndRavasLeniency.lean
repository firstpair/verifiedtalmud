import VerifiedTalmud.Catalog
/-! 23a:3. The first flag marks creating a new scent rather than adding to an existing one, the second Rava’s view. Rava permits it, like roasting meat on coals. -/
namespace Talmud.SmellOnCoalsAndRavasLeniency
open Catalog

def words : List String := ["ומ\"ש", "ממוללו", "ומריח", "בו", "וקוטמו", "ומריח", "בו", "התם", "ריחא", "מיהא", "איתא", "ואוסופי", "הוא", "דקא", "מוסיף", "ריחא", "הכא", "אולודי", "הוא", "דקמוליד", "ריחא", "רבא", "אמר", "על", "גבי", "גחלת", "נמי", "מותר", "מידי", "דהוה", "אבשרא", "אגומרי"]

abbrev smellForbidden (createsNew rava : Bool) : Bool := createsNew && !rava

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 21).take 2 = ["רבא", "אמר"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 16).take 5 = ["הכא", "אולודי", "הוא", "דקמוליד", "ריחא"]) ∧
    (smellForbidden c false = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 21).take 7 = ["רבא", "אמר", "על", "גבי", "גחלת", "נמי", "מותר"]) ∧
    (smellForbidden true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SmellOnCoalsAndRavasLeniency
