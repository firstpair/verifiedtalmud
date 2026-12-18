import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.WaterComparison
open Catalog
set_option autoImplicit false

def selection (p : Person) (o l b : Prop) := p=«rav-ashi» ∧ ((o → b) ∧ (l → ¬b))

def attribution9 : List String := ["ואימא", "כמים", "המתנסכים", "על", "גבי", "המזבח", "אמר", "רבי", "אבהו", "כמים", "רוב", "מים", "מידי", "רוב", "מים", "כתיב", "אלא", "אמר", "רב", "אשי", "כמים", "הנשפכין", "ולא", "כמים", "הניסכין"]

def participant (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((attribution9.drop 6).take 4 = ["אמר", "רבי", "אבהו", "כמים"]) else
  false

theorem conflict (o l b : Prop) (x : selection «rav-ashi» o l b) : (participant «rabbi-abahu» = true) ∧
    (¬(o ∧ l) ∧ (l → ¬o)) := by
  refine ⟨by decide, ?_⟩
  unfold selection at *
  grind

theorem determination (o l b : Prop) (a : o ∨ l) : (participant «rabbi-abahu» = true) ∧
    (selection «rav-ashi» o l b ↔ ((b ↔ o) ∧ (b ↔ ¬l))) := by
  refine ⟨by decide, ?_⟩
  unfold selection at *
  grind

end Talmud.WaterComparison
