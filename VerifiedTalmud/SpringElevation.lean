import VerifiedTalmud.Catalog
/-! 31a:5–6. LOWER BOUND Abaye’s calculation for the spring supplying the bath atop the Water Gate. Ignore additional roof thickness in this bound. -/
namespace Talmud.SpringElevation
open Catalog

def reaches (p : Person) (elevation roof : Nat) :=
  p = «abaye» ∧ 20 + roof + 3 ≤ elevation

theorem minimum (h : Nat) :
    (∃ roof, reaches «abaye» h roof) ↔ 23 ≤ h := by
  constructor
  · rintro ⟨r,hr⟩; simp [reaches] at hr; omega
  · intro hn; exact ⟨0,by simp [reaches]; omega⟩

theorem margin (h r : Nat) (a : reaches «abaye» h r) : r ≤ h-23 := by
  simp [reaches] at a; omega

end Talmud.SpringElevation
