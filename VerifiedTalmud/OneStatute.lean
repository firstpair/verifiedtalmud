import VerifiedTalmud.Catalog

namespace Talmud.OneStatute
open Catalog

/- SOURCE: Sanhedrin 111a:2.
MODELING: Lakish’s omitted statute and Yohanan’s zero learned statutes. Compare on an illustrative partition, assuming unlearned corresponds to omitted. -/

def first (p : Person) (omitted : Nat) := p=«rabbi-shimon-b-lakish» ∧ omitted>0

def second (p : Person) (learned : Nat) := p=«rabbi-yochanan-b-napacha» ∧ learned=0

theorem oneLearned (learned : Nat) (omitted : Nat) : first «rabbi-shimon-b-lakish» omitted ∧ ¬second «rabbi-yochanan-b-napacha» learned ↔ 1≤learned ∧ learned<learned+omitted := by
  unfold first second at *
  grind

theorem noReverse (learned : Nat) (omitted : Nat) (total : Nat) : learned+omitted=total → total>0 → second «rabbi-yochanan-b-napacha» learned → first «rabbi-shimon-b-lakish» omitted := by
  unfold first second at *
  grind

end Talmud.OneStatute
