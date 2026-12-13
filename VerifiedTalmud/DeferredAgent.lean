import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 29b:13-15. Rava allows an impeded agent to leave instructions now for court appointment and delivery after thirty days.
MODEL: Elapsed whole days. Fix an involuntary impediment, model only the time constraint and leave the separate reconciliation objection open.
-/
namespace Talmud.DeferredAgent
open Catalog

def schedule (v : Person) (file appoint deliver : Nat) :=
  v=«rava» ∧ file<30 ∧ 30≤appoint ∧ appoint≤deliver

theorem feasible (f d : Nat) :
    (∃ a, schedule «rava» f a d) ↔ f<30 ∧ 30≤d := by
  constructor
  · rintro ⟨a,h⟩; unfold schedule at h; omega
  · intro h; exact ⟨30,rfl,h.1,Nat.le_refl _,h.2⟩

theorem uniqueDay (f d : Nat) (h : f<30) (k : 30≤d) :
    (∀ a b, schedule «rava» f a d → schedule «rava» f b d → a=b) ↔ d=30 := by
  constructor
  · intro e; exact (e d 30 ⟨rfl,h,k,Nat.le_refl _⟩ ⟨rfl,h,Nat.le_refl _,k⟩)
  · intro e a b x y; unfold schedule at *; omega

end Talmud.DeferredAgent
