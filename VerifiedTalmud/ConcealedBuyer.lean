import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ConcealedBuyer
open Catalog

/- SOURCE: Arakhin 31b:18–19.
MODELING: Compare Hillel’s special deposit route to a direct-acceptance baseline. Rava’s separate two-hundred condition is not automatically governed by the ordinance. -/

def remedy (p : Person) (timely : Prop) (accepts : Prop) (deposited : Prop) := p=Person.hillel ∧ timely ∧ (accepts ∨ deposited)

def direct (timely : Prop) (accepts : Prop) := timely ∧ accepts

def attribution19 : List String := ["גמ׳", "אמר", "רבא", "מתקנתו", "של", "הלל", "הרי", "זה", "גיטיך", "על", "מנת", "שתתני", "לי", "מאתים", "זוז", "ונתנה", "לו", "מדעתו", "מגורשת", "בעל", "כרחו", "אינה", "מגורשת"]

def participant (p : Person) : Bool :=
  if p = «rava» then decide ((attribution19.drop 1).take 2 = ["אמר", "רבא"]) else
  false

theorem addedRedemption (timely : Prop) (accepts : Prop) (deposited : Prop) : (participant «rava» = true) ∧
    (remedy Person.hillel timely accepts deposited ∧ ¬direct timely accepts ↔ timely ∧ deposited ∧ ¬accepts) := by
  refine ⟨by decide, ?_⟩
  unfold remedy direct at *
  grind

theorem unchangedLimit (timely : Prop) (accepts : Prop) (deposited : Prop) : (participant «rava» = true) ∧
    (¬deposited → (remedy Person.hillel timely accepts deposited ↔ direct timely accepts)) := by
  refine ⟨by decide, ?_⟩
  unfold remedy direct at *
  grind

end Talmud.ConcealedBuyer
