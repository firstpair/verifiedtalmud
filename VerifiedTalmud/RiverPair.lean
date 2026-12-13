import VerifiedTalmud.Catalog

namespace Talmud.RiverPair
open Catalog

/- SOURCE: Yoma 9b:17–18.
MODELING: Pappa offers alternative pairs for the encounter. Membership below is symmetric and exclusive to these proposals, with no conclusion about who actually met. -/

def pair (p a b : Person) :=
 p=«rav-pappa» ∧ ((a=«rabbi-shimon-b-lakish» ∧ b=«zeiri») ∨ (a=«zeiri» ∧ b=«rabbi-shimon-b-lakish») ∨
 (a=«rabbah-bar-bar-chanah» ∧ b=«rabbi-elazar-b-pedat») ∨ (a=«rabbi-elazar-b-pedat» ∧ b=«rabbah-bar-bar-chanah»))

theorem first (who : Person) : pair «rav-pappa» «rabbi-shimon-b-lakish» who ↔ who=«zeiri» := by
  simp [pair,show «rabbi-shimon-b-lakish»≠«zeiri» by decide,show «rabbi-shimon-b-lakish»≠«rabbah-bar-bar-chanah» by decide,show «rabbi-shimon-b-lakish»≠«rabbi-elazar-b-pedat» by decide]

theorem second (who : Person) : pair «rav-pappa» who «rabbah-bar-bar-chanah» ↔ who=«rabbi-elazar-b-pedat» := by
  simp [pair,show «rabbah-bar-bar-chanah»≠«zeiri» by decide,show «rabbah-bar-bar-chanah»≠«rabbi-shimon-b-lakish» by decide,show «rabbah-bar-bar-chanah»≠«rabbi-elazar-b-pedat» by decide]

end Talmud.RiverPair
