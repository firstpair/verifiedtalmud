import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 106a:4. Simai through Hiyya bar Abba contrasts three responses to a council. Separate endorsement, silence and departure.
MODEL: record the narrative's favorable outcome for descendants, not a causal law or an exhaustive account of anyone's life.
-/
namespace Talmud.CounselResponses
open Catalog

def row (v p : Person) (endorsed left reward : Prop) :=
  v = «rebbi-simai» ∧
  ((p=«balaam» ∧ endorsed ∧ ¬left ∧ ¬reward) ∨
   (p=«job-of-uz» ∧ ¬endorsed ∧ ¬left ∧ ¬reward) ∨
   (p=«yitro» ∧ ¬endorsed ∧ left ∧ reward))

theorem separates (p : Person) (e l r : Prop) (h : row «rebbi-simai» p e l r) :
    (r ↔ l) ∧ (¬e ∧ ¬r ↔ p=«job-of-uz») := by
  simp [row,«job-of-uz»,«balaam»,«yitro»] at *
  grind

theorem silenceNotDeparture :
    ¬∃ f : Prop → Prop, ∀ p e l r, row «rebbi-simai» p e l r → (f e ↔ r) := by
  rintro ⟨f,h⟩
  have a := h «job-of-uz» False False False (by simp [row])
  have b := h «yitro» False True True (by simp [row])
  grind

theorem identify (p q : Person) (e l r s : Prop)
    (x : row «rebbi-simai» p e l r) (y : row «rebbi-simai» q e l s) :
    p=q ∧ (r ↔ s) := by
  unfold row at *
  grind

end Talmud.CounselResponses
