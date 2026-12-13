import VerifiedTalmud.Catalog

namespace Talmud.PeahProxy
open Catalog

/- SOURCE: Jerusalem Talmud Peah 4:6:5.
MODELING: Two eligibility criteria in Redifa’s report. The text leaves the allocation to Jonah and Yose open. No assumption that the two eligibility predicates are disjoint. -/

def report (via : Person) (take give broad narrow : Nat → Prop) :=
  via = «rebbi-redifa» ∧ (∀ x, broad x ↔ take x ∨ give x) ∧
  (∀ x, narrow x ↔ give x)

theorem gap {t g b n} (h : report «rebbi-redifa» t g b n) (x : Nat) :
    b x ∧ ¬ n x ↔ t x ∧ ¬ g x := by
  rw [h.2.1 x, h.2.2 x]
  exact ⟨fun p => ⟨p.1.resolve_right p.2,p.2⟩,fun p => ⟨Or.inl p.1,p.2⟩⟩

theorem coincident {t g b n} (h : report «rebbi-redifa» t g b n) :
    b = n ↔ ∀ x, t x → g x := by
  constructor
  · rintro rfl x hx
    exact (h.2.2 x).mp ((h.2.1 x).mpr (Or.inl hx))
  · intro e
    funext x
    apply propext
    rw [h.2.1 x,h.2.2 x]
    exact ⟨fun p => p.elim (e x) id,Or.inr⟩

theorem testCase : ∃ b n, report «rebbi-redifa» (· = 1) (· = 2) b n ∧
    b 1 ∧ ¬ n 1 ∧ b 2 ∧ n 2 := by
  exact ⟨fun i => i = 1 ∨ i = 2,(· = 2),⟨rfl,fun _ => Iff.rfl,fun _ => Iff.rfl⟩,
    Or.inl rfl, by decide, Or.inr rfl,rfl⟩

end Talmud.PeahProxy
