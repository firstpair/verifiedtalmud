import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shevuot 2:4:2. Samuel bar Rav Isaac uses the shared word ‘commandments’ to import the fixed assessment.
MODEL: A fixed-value schedule is one constant across all means. Test the analogy with and without the premise that the schedule transfers.
-/
namespace Talmud.FixedOfferingAnalogy
open Catalog

def transferred (v : Person) (base : Nat) (fee : Nat → Nat) :=
  v=«rabbi-shmuel-b-yitzhak» ∧ ∀ m, fee m=base

theorem invariance (x : Nat) (f : Nat → Nat) (h : transferred «rabbi-shmuel-b-yitzhak» x f) (a b : Nat) :
    f a=f b := by
  exact (h.2 a).trans (h.2 b).symm

theorem singleCase (x m : Nat) :
    ∃ f, f m=x ∧ ¬transferred «rabbi-shmuel-b-yitzhak» x f := by
  refine ⟨fun n => if n=m then x else x+1,by simp,?_⟩
  intro h; have q := h.2 (m+1); simp at q

end Talmud.FixedOfferingAnalogy
