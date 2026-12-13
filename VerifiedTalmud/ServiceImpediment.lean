import VerifiedTalmud.Catalog
/-! 76a:7–11. SOURCE the explicitly doubled condition in the resolution. MODELING fulfilled service or an obstacle not attributable to her. -/
namespace Talmud.ServiceImpediment
open Catalog

def effective (p : Person) (done prevented fault : Prop) :=
  done ∨ (p = «rabban-shimon-b-gamliel-(ii)» ∧ prevented ∧ ¬ fault)

theorem difference (d p f : Prop) :
    effective «rabban-shimon-b-gamliel-(ii)» d p f ∧ ¬ effective «rabbi-meir» d p f ↔ ¬ d ∧ p ∧ ¬ f := by
  have h : «rabbi-meir» ≠ «rabban-shimon-b-gamliel-(ii)» := by decide
  simp [effective,h]
  grind

theorem shared (d p f : Prop) (h : f ∨ ¬ p) : effective «rabban-shimon-b-gamliel-(ii)» d p f ↔ effective «rabbi-meir» d p f := by
  have k : «rabbi-meir» ≠ «rabban-shimon-b-gamliel-(ii)» := by decide
  simp [effective,k]
  grind

theorem deathCase : effective «rabban-shimon-b-gamliel-(ii)» False True False ∧ ¬ effective «rabbi-meir» False True False :=
  (difference _ _ _).mpr ⟨id,trivial,id⟩

end Talmud.ServiceImpediment
