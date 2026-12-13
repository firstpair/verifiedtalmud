import VerifiedTalmud.Catalog
/-! Niddah 61a:18–20. SOURCE: Moses fears Og but not Sihon despite shared
parentage. MODEL: compare the brothers only. The proposed merit concerns
a report to Abraham. No assertion about the report's historical accuracy. -/
namespace Talmud.TwoBrothers
open Catalog

def brother (p : Person) := p = «og» ∨ p = «sichon1»
def feared (observer p : Person) := observer = «moses» ∧ p = «og»
def reported (p recipient : Person) := p = «og» ∧ recipient = «abraham»

theorem separating : feared «moses» «og» ∧ ¬feared «moses» «sichon1» := by
  unfold feared
  decide

theorem factor (R : Person → Prop) (h : R «og» ↔ R «sichon1») :
    ¬∀ p, brother p → (feared «moses» p ↔ R p) := by
  intro e
  exact separating.2 ((e _ (.inr rfl)).mpr (h.mp ((e _ (.inl rfl)).mp separating.1)))

theorem kinship : ¬∀ p, brother p → (feared «moses» p ↔ brother p) :=
  factor _ ⟨fun _ => .inr rfl, fun _ => .inl rfl⟩

theorem merit (p : Person) (_ : brother p) :
    feared «moses» p ↔ reported p «abraham» := by simp [feared, reported]

end Talmud.TwoBrothers
