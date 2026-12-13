import VerifiedTalmud.Catalog
/-! SOURCE Jerusalem Sukkah 3:5:2. MODELING Follow the supplied reading for the pomegranate, which interchanges tree and fruit. Compare the two-feature test on just the three proposals. -/
namespace Talmud.EtrogWitnesses
open Catalog

inductive Candidate where | etrog | pomegranate | carob
open Candidate
def fruit (x : Candidate) := x ≠ carob
def wood (x : Candidate) := x ≠ pomegranate
def hadar (p : Person) (x : Candidate) := p = «shimon-bar-yochai» ∧ fruit x ∧ wood x
theorem unique (x : Candidate) : hadar «shimon-bar-yochai» x ↔ x = etrog := by
  cases x <;> simp [hadar,fruit,wood]
theorem required (a b : Prop) :
    (∀ x, (a → fruit x) → (b → wood x) → hadar «shimon-bar-yochai» x) ↔ a ∧ b := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro n
    by_cases ha : a
    · have t := h pomegranate (fun _ => by simp [fruit]) (fun hb => False.elim (n ⟨ha,hb⟩))
      simp [unique] at t
    · have t := h carob (fun h => False.elim (ha h)) (fun _ => by simp [wood])
      simp [unique] at t
  · exact fun h _ f w => ⟨rfl,f h.1,w h.2⟩
theorem reversal : fruit pomegranate ∧ ¬ wood pomegranate ∧ wood carob ∧ ¬ fruit carob := by
  simp [fruit,wood]

end Talmud.EtrogWitnesses
