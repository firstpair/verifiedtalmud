import VerifiedTalmud.Catalog
/-! Moed Katan 28b:23. SOURCE: Rabbi Yochanan's rule and the order
of Job and Eliphaz. MODEL: first speaking times. Two separate utterances
cannot occupy the same position in the sequence. -/
namespace Talmud.FirstConsoler
open Catalog

def prior (speaker : Person) (t : Person → Nat) :=
  speaker = «rabbi-yochanan-b-napacha» ∧ t «job-of-uz» < t «eliphaz-(friend-of-job)»

theorem delay (t : Person → Nat) (h : prior «rabbi-yochanan-b-napacha» t) :
    ∃ gap, t «eliphaz-(friend-of-job)» = t «job-of-uz» + gap + 1 := by
  have a := h.2
  exact ⟨t «eliphaz-(friend-of-job)» - t «job-of-uz» - 1, by omega⟩

theorem translate (n : Nat) (t : Person → Nat) :
    prior «rabbi-yochanan-b-napacha» (fun p => n + t p) ↔ prior «rabbi-yochanan-b-napacha» t := by simp [prior]

theorem tie (t : Person → Nat) (h : t «job-of-uz» = t «eliphaz-(friend-of-job)») : ¬prior «rabbi-yochanan-b-napacha» t := by
  simp [prior,h]

theorem flexible (n : Nat) :
    ∃ t, prior «rabbi-yochanan-b-napacha» t ∧ t «eliphaz-(friend-of-job)» = t «job-of-uz» + n + 1 := by
  refine ⟨fun p => if p = «job-of-uz» then 0 else n+1, ?_⟩
  simp [prior,show «eliphaz-(friend-of-job)» ≠ «job-of-uz» by decide]

end Talmud.FirstConsoler
