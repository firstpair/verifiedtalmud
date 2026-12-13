import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Peah 4:3:5. Abba Shaul praises distribution from every strip but criticizes one part in a hundred.
MODEL: Two strips as a minimal test of the independence of amount and distribution.
-/
namespace Talmud.StripProportion
open Catalog

def criticized (v : Person) (yieldSize a b : Nat) :=
  v=«abba-shaul» ∧ 100*(a+b)=yieldSize

theorem both (a b : Nat) (ha : 0<a) (hb : 0<b) :
    ∃ n, criticized «abba-shaul» n a b ∧ 0<a ∧ 0<b ∧ n≥200 := by
  exact ⟨100*(a+b),⟨rfl,rfl⟩,ha,hb,by omega⟩

theorem concentrated (a b n : Nat) (h : criticized «abba-shaul» n a b) (p : 0<b) :
    criticized «abba-shaul» n (a+b) 0 ∧ a < a+b ∧ ¬(0<a+b ∧ 0<(0:Nat)) := by
  simp [criticized] at *; omega

end Talmud.StripProportion
