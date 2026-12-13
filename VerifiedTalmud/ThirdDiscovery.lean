import VerifiedTalmud.Catalog

/-!
SOURCE: Nazir 65b:1-2. Two versions of Rava differ about removal after the third discovery.
MODEL: Only the reported case after two removals. The second version permits continuing, without making continuation obligatory. Count remaining finds at the original site.
-/
namespace Talmud.ThirdDiscovery
open Catalog

def possible (v : Person) (second : Prop) (left : Nat) :=
  v=«rava» ∧ (left=1 ∨ (second ∧ left=0))

theorem test (n : Nat) :
    possible «rava» True n ∧ ¬possible «rava» False n ↔ n=0 := by
  simp [possible]; omega

theorem uncertainty (n : Nat) :
    (∀ s, possible «rava» s n) ↔ n=1 := by
  constructor
  · intro h; simpa [possible] using h False
  · intro h s; simp [possible,h]

end Talmud.ThirdDiscovery
