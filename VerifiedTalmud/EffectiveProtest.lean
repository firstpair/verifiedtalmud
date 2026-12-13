import VerifiedTalmud.Catalog

namespace Talmud.EffectiveProtest
open Catalog

/- SOURCE: Jerusalem Talmud Sotah 8:2:2.
MODELING: Yohanan limits objection to those able to protest. Yonatan's separate maxim distinguishes receptive and unreceptive audiences. Test joint compliance without identifying either statement as derived from the other. -/

def effectiveProtest (p : Person) (able : Prop) (receptive : Prop) (speak : Prop) :=
 (p=«rabbi-yochanan-b-napacha» ∧ (speak → able)) ∨ (p=«rabbi-yonatan» ∧ (speak ↔ receptive))

theorem contrast (able : Prop) (receptive : Prop) (speak : Prop) : speak ∧ effectiveProtest «rabbi-yochanan-b-napacha» able receptive speak ∧ effectiveProtest «rabbi-yonatan» able receptive speak ↔ speak ∧ able ∧ receptive := by
  have ne : «rabbi-yochanan-b-napacha» ≠ «rabbi-yonatan» := by decide
  unfold effectiveProtest; grind

theorem intersection (able : Prop) (receptive : Prop) (speak : Prop) : ¬speak → ((effectiveProtest «rabbi-yochanan-b-napacha» able receptive speak ∧ effectiveProtest «rabbi-yonatan» able receptive speak) ↔ ¬receptive) := by
  have ne : «rabbi-yochanan-b-napacha» ≠ «rabbi-yonatan» := by decide
  unfold effectiveProtest; grind

end Talmud.EffectiveProtest
