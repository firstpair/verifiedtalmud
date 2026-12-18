import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.DeferredAcceptance
open Catalog

/- SOURCE: Sanhedrin 61a:12–13.
MODELING: Model Rabba’s juxtaposed speech and action grounds and the answer distinguishing acceptance explicitly deferred until action. -/

def speech (p : Person) (spoken : Prop) (liable : Prop) := p=«rabbah-b-nachmani» ∧ (spoken → liable)

def conditionalRule (spoken : Prop) (acted : Prop) (deferred : Prop) (liable : Prop) := liable ↔ acted ∨ (spoken ∧ ¬deferred)

def attribution12 : List String := ["רב", "המנונא", "אירכסו", "ליה", "תורי", "פגע", "ביה", "רבה", "רמא", "ליה", "מתני'", "אהדדי", "תנן", "העובד", "עבודת", "כוכבים", "עובד", "אין", "אומר", "לא", "והאנן", "תנן", "האומר", "אעבוד", "אלך", "ואעבוד", "נלך", "ונעבוד"]

def participant (p : Person) : Bool :=
  if p = «rav-hamnuna-unspecified-bavli» then decide ((attribution12.drop 0).take 2 = ["רב", "המנונא"]) else
  false

theorem exception (spoken : Prop) (acted : Prop) (deferred : Prop) (liable : Prop) : (participant «rav-hamnuna-unspecified-bavli» = true) ∧
    (conditionalRule spoken acted deferred liable → (¬speech «rabbah-b-nachmani» spoken liable ↔ spoken ∧ deferred ∧ ¬acted)) := by
  refine ⟨by decide, ?_⟩
  unfold speech conditionalRule at *
  grind

theorem jointEffect (spoken : Prop) (acted : Prop) (deferred : Prop) (liable : Prop) : (participant «rav-hamnuna-unspecified-bavli» = true) ∧
    (conditionalRule spoken acted deferred liable → ¬deferred → speech «rabbah-b-nachmani» spoken liable ∧ (acted → liable)) := by
  refine ⟨by decide, ?_⟩
  unfold speech conditionalRule at *
  grind

end Talmud.DeferredAcceptance
