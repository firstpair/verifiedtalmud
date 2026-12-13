import VerifiedTalmud.Catalog

namespace Talmud.PouchExchange
open Catalog

/- SOURCE: Bava Metzia 46b:10.
MODELING: The response to Reish Lakish’s pouch example treats both denominations as uncurrent. Test whether either pouch supplies evidence for exchange with current money. -/

def pouchExchange (p : Person) (kingdom : Prop) (province : Prop) := p=«rabbi-shimon-b-lakish» ∧ (¬kingdom ∨ ¬province)

theorem criterion (kingdom : Prop) (province : Prop) : ¬pouchExchange «rabbi-shimon-b-lakish» kingdom province ↔ kingdom ∧ province := by
  unfold pouchExchange at *
  grind

theorem consequence (province : Prop) : pouchExchange «rabbi-shimon-b-lakish» False province ∧ ¬pouchExchange «rabbi-shimon-b-lakish» True province ↔ province := by
  unfold pouchExchange at *
  grind

end Talmud.PouchExchange
