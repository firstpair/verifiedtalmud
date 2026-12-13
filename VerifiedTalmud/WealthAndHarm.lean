import VerifiedTalmud.Catalog

namespace Talmud.WealthAndHarm
open Catalog

/- SOURCE: Pesachim 119a:12.
MODELING: Read Lakish's Korah example alongside Elazar's image of wealth as support. Test taking support to guarantee freedom from harm. -/

def instanceCase (p : Person) (riches : Prop) (harm : Prop) := p=«rabbi-shimon-b-lakish» ∧ riches ∧ harm

def supports (riches : Prop) (support : Prop) := riches → support

theorem failedSafeguard (riches : Prop) (support : Prop) (harm : Prop) : instanceCase «rabbi-shimon-b-lakish» riches harm → supports riches support → ¬(support → ¬harm) := by
  unfold instanceCase supports at *
  grind

theorem whatGuardingRequires (riches : Prop) (support : Prop) (harm : Prop) : instanceCase «rabbi-shimon-b-lakish» riches harm → supports riches support → ∀ g : Prop, ((support ∧ g → ¬harm) ↔ ¬g) := by
  unfold instanceCase supports at *
  grind

end Talmud.WealthAndHarm
