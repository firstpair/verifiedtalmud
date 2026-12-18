import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.WaterReturn
open Catalog
set_option autoImplicit false

def returnRisk (p : Person) (j m r : Nat) := p=«rav» ∧ (j<m ∧ r≤j)

def attribution6 : List String := ["א\"ר", "זריקא", "אמר", "ר\"א", "כל", "המזלזל", "בנטילת", "ידים", "נעקר", "מן", "העולם", "אמר", "רב", "חייא", "בר", "אשי", "אמר", "רב", "מים", "ראשונים", "צריך", "שיגביה", "ידיו", "למעלה", "מים", "אחרונים", "צריך", "שישפיל", "ידיו", "למטה", "תניא", "נמי", "הכי", "הנוטל", "ידיו", "צריך", "שיגביה", "ידיו", "למעלה", "שמא", "יצאו", "המים", "חוץ", "לפרק", "ויחזרו", "ויטמאו", "את", "הידים"]

def participant (p : Person) : Bool :=
  if p = «rabbi-zerika» then decide ((attribution6.drop 1).take 1 = ["זריקא"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((attribution6.drop 3).take 1 = ["ר\"א"]) else
  if p = «rav-chiya-b-ashi» then decide ((attribution6.drop 12).take 4 = ["רב", "חייא", "בר", "אשי"]) else
  false

theorem range (j m r : Nat) : (participant «rabbi-zerika» = true ∧
     participant «rabbi-elazar-b-pedat» = true ∧
     participant «rav-chiya-b-ashi» = true) ∧
    (returnRisk «rav» j m r ↔ r≤j ∧ j+1≤m) := by
  refine ⟨by decide, ?_⟩
  unfold returnRisk at *
  grind

theorem uncertain (j k m r : Nat) (h : j<k) (x : returnRisk «rav» j m r) : (participant «rabbi-zerika» = true ∧
     participant «rabbi-elazar-b-pedat» = true ∧
     participant «rav-chiya-b-ashi» = true) ∧
    ((¬ returnRisk «rav» k m r ↔ m≤k) ∧ r<m) := by
  refine ⟨by decide, ?_⟩
  unfold returnRisk at *
  grind

end Talmud.WaterReturn
