import VerifiedTalmud.Catalog

namespace Talmud.SharedBalcony
open Catalog

/- SOURCE: Eruvin 88a:9–13.
MODELING: Test Sheshet's answer to the objection. Use joint participation as excluding unauthorized use and let the return rule remove the alleged restriction only for unauthorized use. -/

def answer (p : Person) (joint : Prop) (unauthorized : Prop) := p=«rav-sheshet» ∧ joint ∧ ¬unauthorized

def returnRule (unauthorized : Prop) (restriction : Prop) := unauthorized → ¬restriction

def reports : List (Person × Person) := [(«rabbah-b-nachmani», «rabbi-chiyya»), («rav-yosef-b-chiyya», «rabbi-oshaya»)]

theorem noContradiction (joint : Prop) (unauthorized : Prop) : (reports.map Prod.fst = [«rabbah-b-nachmani», «rav-yosef-b-chiyya»] ∧ reports.map Prod.snd = [«rabbi-chiyya», «rabbi-oshaya»]) ∧
    (answer «rav-sheshet» joint unauthorized → ∀ b : Prop, returnRule unauthorized b) := by
  refine ⟨by decide, ?_⟩
  unfold answer returnRule at *
  grind

theorem missingCondition (unauthorized : Prop) (restriction : Prop) : restriction → (¬returnRule unauthorized restriction ↔ unauthorized) := by
  unfold returnRule at *
  grind

end Talmud.SharedBalcony
