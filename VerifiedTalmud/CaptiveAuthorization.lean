import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 38b:13. Rav and Shmuel on a relative managing a captive's estate. Nahman's rulings also separate management from selling a deposit.
MODEL: Distinguish the two binary rulings, ignoring unrelated appointment conditions.
-/
namespace Talmud.CaptiveAuthorization
open Catalog

def manage (v : Person) (deathReport : Prop) :=
  deathReport ∨ v = «shmuel-(amora)» ∨ v = «rav-nachman-b-yaakov»

def nahman (v : Person) (sell : Prop) :=
  v = «rav-nachman-b-yaakov» ∧ ¬ sell

def attribution10 : List String := ["הכי", "נמי", "מסתברא", "דאמר", "רבא", "אמר", "רב", "נחמן", "הלכה", "כדברי", "חכמים", "ואמר", "רב", "נחמן", "מורידין", "קרוב", "לנכסי", "שבוי", "אלא", "ש\"מ", "תרי", "טעמי", "נינהו", "שמע", "מינה"]

def participant (p : Person) : Bool :=
  if p = «rava» then decide ((attribution10.drop 4).take 1 = ["רבא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((attribution10.drop 5).take 4 = ["אמר", "רב", "נחמן", "הלכה"]) else
  false

theorem separates (d : Prop) :
    (manage «rav» d ↔ manage «shmuel-(amora)» d) ↔ d := by
  simp [manage, «rav», «shmuel-(amora)», «rav-nachman-b-yaakov»]

theorem noLink (d : Prop) :
    (participant «rava» = true ∧
     participant «rav-nachman-b-yaakov» = true) ∧
    (¬ ∀ v s, nahman v s → manage v d → s) := by
  refine ⟨by decide, ?_⟩
  intro h
  exact h «rav-nachman-b-yaakov» False ⟨rfl,id⟩ (Or.inr (Or.inr rfl))

theorem aligns (d : Prop) :
    (manage «rav-nachman-b-yaakov» d ↔ manage «shmuel-(amora)» d) ∧
    (¬ manage «rav» d → ¬ d) := by
  simp [manage]; grind

end Talmud.CaptiveAuthorization
