import VerifiedTalmud.Catalog

namespace Talmud.PeaceAndChronology
open Catalog

/- SOURCE: Moed Katan 28b:20–22.
MODELING: Compare Yohanan's two explanations of peaceful ends as chronological constraints. Treat events as strictly ordered ticks only for pairs mentioned. -/

def zedekiahCase (p : Person) (nebuch : Nat) (zed : Nat) := p=«zedekiah» ∧ nebuch<zed

def josiahCase (p : Person) (jos : Nat) (destroy : Nat) := p=«josiah» ∧ jos<destroy

theorem possibleJointOrder (nebuch : Nat) (zed : Nat) (jos : Nat) (destroy : Nat) : zedekiahCase «zedekiah» nebuch zed → josiahCase «josiah» jos destroy → destroy<zed → jos+2≤zed := by
  unfold zedekiahCase josiahCase at *
  grind

theorem independentExplanations (nebuch : Nat) (zed : Nat) (jos : Nat) (destroy : Nat) : zedekiahCase «zedekiah» nebuch zed → josiahCase «josiah» jos destroy → zed<jos → nebuch<destroy ∧ zed<destroy := by
  unfold zedekiahCase josiahCase at *
  grind

end Talmud.PeaceAndChronology
