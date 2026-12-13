import VerifiedTalmud.Catalog
/-! Sukkah 39a:2–3. Abaye explains an extension of repetition
from Psalm 118:21 through the end (v. 29). Parameterize the prior starting point.
The verse about Ahimaaz supplies the sense of precedence in the adjacent argument. -/
namespace Talmud.HallelExtension
open Catalog

def twice (p : Person) (oldStart v : Nat) :=
  v ≤ 29 ∧ ((p = «rabi» ∧ oldStart ≤ v) ∨ (p = «rabbi-elazar-b-parta» ∧ 21 ≤ v))
theorem extra (s v : Nat) :
    twice «rabbi-elazar-b-parta» s v ∧ ¬twice «rabi» s v ↔ 21 ≤ v ∧ v < s ∧ v ≤ 29 := by
  simp [twice, show «rabbi-elazar-b-parta» ≠ «rabi» by decide, show «rabi» ≠ «rabbi-elazar-b-parta» by decide]
  omega
theorem preserves (s v : Nat) (a : 21 ≤ s) (h : twice «rabi» s v) : twice «rabbi-elazar-b-parta» s v := by
  simp [twice,show «rabi» ≠ «rabbi-elazar-b-parta» by decide] at h
  exact ⟨h.1,.inr ⟨rfl,Nat.le_trans a h.2⟩⟩
theorem strict (s : Nat) : (∃ v, twice «rabbi-elazar-b-parta» s v ∧ ¬twice «rabi» s v) ↔ 21 < s := by
  simp only [extra]
  constructor
  · rintro ⟨v,h,k,_⟩
    omega
  · intro h
    exact ⟨21,by omega⟩
def overtakes (p : Person) (a b : Nat) := p = «ahimaaz» ∧ a < b
theorem precedence (a b d : Nat) (h : overtakes «ahimaaz» a b) :
    overtakes «ahimaaz» (a+d) b ↔ d < b-a := by
  unfold overtakes at *
  simp
  omega

end Talmud.HallelExtension
