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

theorem separates (d : Prop) :
    (manage «rav» d ↔ manage «shmuel-(amora)» d) ↔ d := by
  simp [manage, «rav», «shmuel-(amora)», «rav-nachman-b-yaakov»]

theorem noLink (d : Prop) :
    ¬ ∀ v s, nahman v s → manage v d → s := by
  intro h
  exact h «rav-nachman-b-yaakov» False ⟨rfl,id⟩ (Or.inr (Or.inr rfl))

theorem aligns (d : Prop) :
    (manage «rav-nachman-b-yaakov» d ↔ manage «shmuel-(amora)» d) ∧
    (¬ manage «rav» d → ¬ d) := by
  simp [manage]; grind

end Talmud.CaptiveAuthorization
