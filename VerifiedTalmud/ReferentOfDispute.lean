import VerifiedTalmud.Catalog

namespace Talmud.ReferentOfDispute
open Catalog

/- SOURCE: Jerusalem Talmud Avodah Zarah 4:12:5.
MODELING: Apply the redirection of Yannai’s report about Shimon ben Elazar to the subsequent case only. Here and later represent actual disagreements. Silence is not agreement. -/

def evidence (source subject : Person) (nextCase : Prop) := source=«rabbi-yannai» ∧ subject=«rabbi-shimon-b-elazar» ∧ nextCase

def shared (here : Prop) (later : Prop) := here ↔ later

theorem noBackwardInference (here : Prop) (later : Prop) : evidence «rabbi-yannai» «rabbi-shimon-b-elazar» later → (shared here later ↔ here) := by
  unfold evidence shared at *
  grind

theorem additionalPremise  : evidence «rabbi-yannai» «rabbi-shimon-b-elazar» True ∧ ¬shared False True ∧ shared True True := by
  unfold evidence shared at *
  grind

end Talmud.ReferentOfDispute
