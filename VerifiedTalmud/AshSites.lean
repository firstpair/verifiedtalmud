import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 104b:3–5. DISPUTE Restrict to the bulls and goats designated for burning, separating disqualification on exit from an earlier disqualification after sprinkling. -/
namespace Talmud.AshSites
open Catalog

inductive Stage where | before | after | onExit | proper deriving DecidableEq
inductive Site where | court | mount | outside deriving DecidableEq
def site (p : Person) : Stage → Site
  | .before => .court
  | .after => if p = «levi-b-sisi» then .court else .mount
  | .onExit => .mount
  | .proper => .outside

def attribution3 : List String := ["אמר", "רב", "נחמן", "אמר", "רבה", "בר", "אבוה", "שלשה", "בית", "הדשנין", "הן", "בית", "הדשן", "גדול", "היה", "בעזרה", "ששם", "שורפין", "פסולי", "קדשי", "קדשים", "ואימורי", "קדשים", "קלים", "ופרים", "הנשרפין", "ושעירים", "הנשרפין", "שאירע", "בהן", "פסול", "קודם", "זריקה"]

def participant (p : Person) : Bool :=
  if p = «rabbah-b-avuha» then decide ((attribution3.drop 4).take 3 = ["רבה", "בר", "אבוה"]) else
  false

theorem difference (s : Stage) : (participant «rabbah-b-avuha» = true) ∧
    (site «rav-nachman-b-yaakov» s ≠ site «levi-b-sisi» s ↔ s = .after) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem recover (a b : Stage) :
    (participant «rabbah-b-avuha» = true) ∧
    ((site «rav-nachman-b-yaakov» a = site «rav-nachman-b-yaakov» b ∧ site «levi-b-sisi» a = site «levi-b-sisi» b) ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem individualLoss : (participant «rabbah-b-avuha» = true) ∧
    (site «levi-b-sisi» .before = site «levi-b-sisi» .after ∧
    site «rav-nachman-b-yaakov» .after = site «rav-nachman-b-yaakov» .onExit) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AshSites
