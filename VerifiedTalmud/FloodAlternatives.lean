import VerifiedTalmud.Catalog

namespace Talmud.FloodAlternatives
open Catalog

/- SOURCE: Sanhedrin 108b:2–3.
MODELING: In Rava's exposition compare the crowd's list of anticipated sources with Noah's new alternative, treating it as outside the claimed coverage. -/

def plan (p : Person) (listed : Prop) (prepared : Prop) := p=rava ∧ (listed → prepared)

def reply (p : Person) (listed : Prop) (extra : Prop) (prepared : Prop) := p=«noah» ∧ extra ∧ ¬listed ∧ ¬prepared

def overclaim (listed : Prop) (extra : Prop) (prepared : Prop) := listed ∨ extra → prepared

theorem counterexample (listed : Prop) (extra : Prop) (prepared : Prop) : reply «noah» listed extra prepared → plan rava listed prepared ∧ ¬overclaim listed extra prepared := by
  unfold plan reply overclaim at *
  grind

theorem exactWeakness (listed : Prop) (extra : Prop) (prepared : Prop) : plan rava listed prepared → (¬overclaim listed extra prepared ↔ extra ∧ ¬prepared ∧ ¬listed) := by
  unfold plan overclaim at *
  grind

end Talmud.FloodAlternatives
