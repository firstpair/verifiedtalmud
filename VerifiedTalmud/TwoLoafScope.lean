import VerifiedTalmud.Catalog

/-!
SOURCE: Nedarim 82b:2-3. Shmuel extends annulment to the other loaf. Rabbi Yoḥanan limits it to the afflicting one.
MODEL: Use symmetric affliction flags, restricting conclusions to the mixed pair in the passage.
-/
namespace Talmud.TwoLoafScope
open Catalog

def test (v : Person) (thisLoaf otherLoaf : Prop) := thisLoaf ∨ v=«shmuel-(amora)» ∧ otherLoaf

theorem extra (a b : Prop) :
    (test «shmuel-(amora)» a b ∧ ¬test «rabbi-yochanan-b-napacha» a b) ↔ ¬a ∧ b := by
  simp [test,«shmuel-(amora)»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem pair (a b : Prop) (h : ¬(a ↔ b)) :
    test «shmuel-(amora)» a b ∧ test «shmuel-(amora)» b a ∧ ¬(test «rabbi-yochanan-b-napacha» a b ∧ test «rabbi-yochanan-b-napacha» b a) := by
  simp [test,«shmuel-(amora)»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.TwoLoafScope
