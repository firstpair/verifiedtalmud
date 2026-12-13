import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 59a:8. Zeira links protest to acquired privilege. The rival reading permits protest even above four cubits.
MODEL: Exclude exact equality as the cited contrast speaks only of below and above. The later bench argument motivates the difference.
-/
namespace Talmud.HighWindowObjection
open Catalog

def protest (v : Option Person) (height cubit : Nat) :=
  height<4*cubit ∨ (v=none ∧ 4*cubit<height)

theorem split (h c : Nat) :
    (protest none h c ∧ ¬protest (some «rav-zera») h c) ↔ 4*c<h := by
  simp [protest]; omega

theorem lowering (h c d : Nat) (k : 4*c<h) (p : 0<c) :
    protest (some «rav-zera») (h-d) c ↔ h-4*c<d := by
  simp [protest]; omega

end Talmud.HighWindowObjection
