import VerifiedTalmud.Catalog

namespace Talmud.RainPortion
open Catalog

/- SOURCE: Taanit 19b:10–11.
MODELING: Model the Sunday and Friday comparison by available time before a deadline. The analogy separates quantity and timing. No measured weather, climate trend, or precise baking duration is assumed. -/

def analogy (speaker : Person) (issued need deadline : Nat) :=
  speaker = «rabbi-elazar-b-parta» ∧ issued + need ≤ deadline

theorem separate (s f n d : Nat) :
    analogy «rabbi-elazar-b-parta» s n d ∧ ¬ analogy «rabbi-elazar-b-parta» f n d ↔
    s+n ≤ d ∧ d < f+n := by
  simp [analogy]

theorem possible (s f d : Nat) (hf : f ≤ d) :
    (∃ n, analogy «rabbi-elazar-b-parta» s n d ∧
      ¬ analogy «rabbi-elazar-b-parta» f n d) ↔ s < f := by
  simp only [separate]
  constructor
  · rintro ⟨n,h⟩
    omega
  · intro h
    exact ⟨d-s,by omega⟩

theorem fixedPortion (n : Nat) :
    analogy «rabbi-elazar-b-parta» 0 n 6 ∧
      ¬ analogy «rabbi-elazar-b-parta» 5 n 6 ↔ 1 < n ∧ n ≤ 6 := by
  rw [separate]
  omega

end Talmud.RainPortion
