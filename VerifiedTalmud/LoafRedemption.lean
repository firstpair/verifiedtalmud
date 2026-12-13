import VerifiedTalmud.Catalog

namespace Talmud.LoafRedemption
open Catalog

/- SOURCE: Jerusalem Talmud Avodah Zarah 3:12:1.
MODELING: Model the dispute over disposing of the benefit of a loaf mixed with others. Use a stipulated positive benefit amount and a sufficient disposal threshold, without determining market value. The objection denies the remedy at any amount. -/

def remedy (p : Option Person) (value disposed : Nat) :=
  p=some Person.eliezer ∧ value≤disposed

theorem deficit (v d x : Nat) :
    remedy (some Person.eliezer) v (d+x) ↔ v-d≤x := by
  simp [remedy]
  omega

theorem contrast (v d : Nat) :
    (remedy (some Person.eliezer) v d ∧ ¬remedy none v d) ↔ v-d=0 := by
  simp [remedy]
  omega

theorem uncertain (low high d : Nat) (h : low≤high) :
    (∀ v, low≤v → v≤high → remedy (some Person.eliezer) v d) ↔ high≤d := by
  constructor
  · intro f
    exact (f high h (Nat.le_refl _)).2
  · intro a v _ b
    exact ⟨rfl,Nat.le_trans b a⟩

end Talmud.LoafRedemption
