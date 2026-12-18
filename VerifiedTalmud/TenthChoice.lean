import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.TenthChoice
open Catalog
set_option autoImplicit false

/- Keep separate the broad candidate class and the special
   condition imposed by the answer. This concerns designation only. -/
def candidate (objector : Person) (lesser intended : Prop) :=
  objector = «rav-yitzhak-b-rabbi» ∧ lesser ∧ intended

def survives (lesser intended tenth : Prop) :=
  lesser ∧ intended ∧ tenth

def attribution4 : List String := ["רבי", "יוסי", "ברבי", "אבין", "אמר", "דוחין", "קדשים", "קלים", "אצל", "קדשים", "קלים", "ואין", "דוחין", "קדשים", "קלים", "אצל", "קדשי", "קדשים"]

def participant (p : Person) : Bool :=
  if p = «rebbi-yose-b-rebbu-abun» then decide ((attribution4.drop 0).take 4 = ["רבי", "יוסי", "ברבי", "אבין"]) else
  false

theorem loss (l i t : Prop) :
    (participant «rebbi-yose-b-rebbu-abun» = true) ∧
    (candidate «rav-yitzhak-b-rabbi» l i ∧ ¬survives l i t ↔ l ∧ i ∧ ¬t) := by
  refine ⟨by decide, ?_⟩
  unfold candidate survives
  grind

theorem class_alone (f : Prop → Prop → Prop) :
    (participant «rebbi-yose-b-rebbu-abun» = true) ∧
    (¬∀ l i t, candidate «rav-yitzhak-b-rabbi» l i → (f l i ↔ survives l i t)) := by
  refine ⟨by decide, ?_⟩
  intro h
  have yes := h True True True ⟨rfl,trivial,trivial⟩
  have no := h True True False ⟨rfl,trivial,trivial⟩
  simp [survives] at yes no
  exact no yes

end Talmud.TenthChoice
