import VerifiedTalmud.Catalog

namespace Talmud.PersonalScope
open Catalog

/- SOURCE: Shabbat 94b:7.
MODELING: Eleazar limits the possible dispute to one’s own nails. Contrast the rejected extension to a friend and keep the decision for oneself open. -/

def limit (p : Person) (own : Prop) (liable : Prop) := p=«rabbi-elazar-b-pedat» ∧ (liable → own)

def extensionRule (own : Prop) (liable : Prop) := ¬own → liable

theorem incompatibleExtension (own : Prop) (liable : Prop) : limit «rabbi-elazar-b-pedat» own liable → (extensionRule own liable ↔ own) := by
  unfold limit extensionRule at *
  grind

theorem noSelfDecision (own : Prop) : own → limit «rabbi-elazar-b-pedat» own True ∧ limit «rabbi-elazar-b-pedat» own False := by
  unfold limit at *
  grind

end Talmud.PersonalScope
