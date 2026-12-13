import VerifiedTalmud.Catalog
/-! 109a:7. Use equal units for the three portions of the tower in Rabbi Yoḥanan’s report. -/
namespace Talmud.TowerThirds
open Catalog

def division (who : Person) (total burnt sunk left : Nat) :=
  who = «rabbi-yochanan-b-napacha» ∧ total = burnt + sunk + left ∧ burnt = sunk ∧ sunk = left

theorem recover {n a b c : Nat} (h : division «rabbi-yochanan-b-napacha» n a b c) :
    n % 3 = 0 ∧ c = n / 3 ∧ a + b = 2 * c := by
  unfold division at h
  omega

theorem realizable (n : Nat) : (∃ a b c, division «rabbi-yochanan-b-napacha» n a b c) ↔ n % 3 = 0 := by
  constructor
  · rintro ⟨a,b,c,h⟩
    exact (recover h).1
  · intro h
    exact ⟨n/3,n/3,n/3,rfl,by omega,rfl,rfl⟩

end Talmud.TowerThirds
