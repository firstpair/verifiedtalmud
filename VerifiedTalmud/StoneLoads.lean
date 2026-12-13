import VerifiedTalmud.Catalog

namespace Talmud.StoneLoads
open Catalog
set_option autoImplicit false

/-! Sotah 34a:6–10. MODELING: Use a common load unit.
A stone is an example of a self-lifted load. Treating it as
a maximum and projecting the ratio to every bearer are additional
assumptions in the numerical reconstruction. -/

def estimate (selfLoad count : Nat) := count * (3 * selfLoad)

theorem two_readings (s : Nat) :
    estimate s 8 = 2 * estimate s 4 ∧ estimate s 4 = 12*s := by
  unfold estimate
  omega

/-- Permit error in the joint stone estimate attributed to
Abba Ḥalafta and his two colleagues. -/
def near (n m error : Nat) := n ≤ m + error ∧ m ≤ n + error

theorem tolerance (s e : Nat) :
    near s 40 e ↔ near (estimate s 8) 960 (24*e) := by
  unfold near estimate
  omega

theorem four_or_eight (a b e : Nat) (x : near a 40 e) (y : near b 40 e) (bound : 3*e < 40) :
    estimate a 4 < estimate b 8 := by
  unfold near at x y
  unfold estimate
  omega

/-- A witnessed load bounds capacity from below, not above. -/
theorem measurement_alone (lift : Person → Nat) (s : Nat)
    (recorded : lift «abba-halafta» = s) (maximum : Nat) :
    ∃ capacity, lift «abba-halafta» ≤ capacity ∧
      maximum < estimate capacity 8 ∧ estimate s 8 < estimate capacity 8 := by
  refine ⟨s+maximum+1,?_⟩
  unfold estimate
  omega

theorem two_exceptions (inParty carries : Person → Prop)
    (none : ∀ p, inParty p → (¬ carries p ↔ p = «joshua» ∨ p = «caleb»))
    (a b : Person) (ia : inParty a) (ib : inParty b) (ha : ¬ carries a) (hb : ¬ carries b) (different : a ≠ b) :
    (a = «joshua» ∧ b = «caleb») ∨ (a = «caleb» ∧ b = «joshua») := by
  have x := (none a ia).mp ha
  have y := (none b ib).mp hb
  grind

theorem allocation (cluster pomegranate fig empty : Nat)
    (team : cluster + pomegranate + fig + empty = 12)
    (one : pomegranate = 1) (also : fig = 1) (rest : empty = 2) :
    cluster = 8 ∧ estimate 40 cluster = 960 := by
  have h : cluster = 8 := by omega
  subst cluster
  exact ⟨rfl,rfl⟩

end Talmud.StoneLoads
