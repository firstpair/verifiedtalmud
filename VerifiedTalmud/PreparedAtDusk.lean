import VerifiedTalmud.Catalog

namespace Talmud.PreparedAtDusk
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 24:4:1.
MODELING: Consider Judah’s preparedness exception only for an item already in the stated condition by observation. Use a strict before-Sabbath threshold. Treat equality as the first instant of the Sabbath. No practical handling advice is intended. -/

def prepared (p : Person) (change dusk : Nat) :=
  p = «rabbi-yehudah-b-ilai» ∧ change < dusk

theorem uncertain (low high d : Nat) (order : low ≤ high) :
    (∃ a b, low ≤ a ∧ a ≤ high ∧ low ≤ b ∧ b ≤ high ∧
      prepared «rabbi-yehudah-b-ilai» a d ∧ ¬prepared «rabbi-yehudah-b-ilai» b d)
      ↔ low < d ∧ d ≤ high := by
  simp only [prepared,eq_self,true_and]
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_⟩
    omega
  · intro h
    exact ⟨low,high,by omega⟩

theorem laterObservation (d t : Nat) (positive : 0 < d) (today : d ≤ t) :
    ∃ a b, a ≤ t ∧ b ≤ t ∧ prepared «rabbi-yehudah-b-ilai» a d ∧
      ¬prepared «rabbi-yehudah-b-ilai» b d := by
  exact ⟨d-1,d,by simp [prepared]; omega⟩

theorem robust (lo hi d : Nat) (h : lo ≤ hi) :
    (∀ t, lo ≤ t → t ≤ hi → prepared «rabbi-yehudah-b-ilai» t d) ↔ hi < d := by
  constructor
  · exact fun k => (k hi h (Nat.le_refl _)).2
  · simp only [prepared,eq_self,true_and]
    intros
    omega

end Talmud.PreparedAtDusk
