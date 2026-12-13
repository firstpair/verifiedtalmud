import VerifiedTalmud.Catalog

namespace Talmud.VowPanel
open Catalog

/- SOURCE: Jerusalem Talmud Nedarim 10:8:9.
MODELING: Zeira participates in reporting the three-person route. Compare the initial geographic limitation with Caesarea’s view on the presence of an elder. Count available qualified people only. -/

def restricted (p : Person) (qualified : Nat) (elder : Prop) := p=«rav-zera» ∧ 3≤qualified ∧ ¬elder

def broad (qualified : Nat) := 3≤qualified

theorem difference (qualified : Nat) (elder : Prop) : broad qualified ∧ ¬restricted «rav-zera» qualified elder ↔ elder ∧ qualified≥3 := by
  unfold restricted broad at *
  grind

theorem decisiveArrival (qualified : Nat) : ¬restricted «rav-zera» qualified False ∧ restricted «rav-zera» (qualified+1) False ↔ qualified=2 := by
  unfold restricted at *
  grind

end Talmud.VowPanel
