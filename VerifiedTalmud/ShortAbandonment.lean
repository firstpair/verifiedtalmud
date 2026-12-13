import VerifiedTalmud.Catalog

namespace Talmud.ShortAbandonment
open Catalog

/- SOURCE: Jerusalem Peah 6:1:7.
MODELING: Separate unspecified abandonment from the fixed-term baraita. For the latter assume the term is still active. Acquisition is by either party and persists through the test. -/

def extension (reporter : Person) (can : Nat → Prop) :=
  reporter = «rebbi-simeon-dima» ∧ ∃ d, 3 < d ∧ can d

def fixed (reader : Person) (term day owner other : Nat) :=
  reader = «rav-zera» ∧ day < term ∧ day < owner ∧ day < other

theorem refutesCutoff (can : Nat → Prop) (h : extension «rebbi-simeon-dima» can) :
    ¬ (∀ d, can d → d ≤ 3) := by
  obtain ⟨_,d,hd,c⟩ := h
  exact fun t => Nat.not_le_of_gt hd (t d c)

theorem noExtrapolation :
    ∃ can, extension «rebbi-simeon-dima» can ∧ ¬ can 5 := by
  exact ⟨fun d => d ≤ 4, ⟨rfl,4,by decide,by decide⟩, by decide⟩

theorem activeTerms (s t d a b : Nat) (hs : d < s) (ht : d < t) :
    fixed «rav-zera» s d a b ↔ fixed «rav-zera» t d b a := by
  simp [fixed,hs,ht,and_comm]

theorem firstAcquisition (t d a b : Nat) (active : d+1 < t) :
    fixed «rav-zera» t d a b ∧ ¬ fixed «rav-zera» t (d+1) a b ↔
    min a b = d+1 := by
  simp only [fixed,true_and]
  omega

end Talmud.ShortAbandonment
