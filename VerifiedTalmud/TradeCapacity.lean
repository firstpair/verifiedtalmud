import VerifiedTalmud.Catalog

namespace Talmud.TradeCapacity
open Catalog

/- SOURCE: Bava Batra 155b:6.
MODELING: Keep the age in Giddel’s question fixed. Rava’s positive response supplies sufficient competence, without a converse about other cases. -/

def reply (p : Person) (understands : Prop) (buy : Prop) (sell : Prop) := p=rava ∧ (understands → buy ∧ sell)

theorem asymmetricDecisions (understands : Prop) (buy : Prop) (sell : Prop) : reply rava understands buy sell → ¬(buy ↔ sell) → ¬understands := by
  unfold reply at *
  grind

theorem noConverse (buy : Prop) (sell : Prop) : buy → sell → reply rava True buy sell ∧ reply rava False buy sell := by
  unfold reply at *
  grind

end Talmud.TradeCapacity
