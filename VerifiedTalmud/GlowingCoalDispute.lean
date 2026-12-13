import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 27a:11-12. Shmuel and Rabbi Yohanan are associated with two unattributed alternatives on glowing coals.
MODEL: Represent the unordered pair by a flag selecting the narrower permission. Include the direct flame case distinguishing the broader reading as suggested by Rav Pappa.
-/
namespace Talmud.GlowingCoalDispute
open Catalog

def test (v w : Person) (n g f : Prop) := v=«shmuel-(amora)» ∧ w=«rabbi-yochanan-b-napacha» ∧ (¬f ∧ ¬(n ∧ g))

theorem criterion (g f : Prop) :
    test «shmuel-(amora)» «rabbi-yochanan-b-napacha» False g f ∧ ¬test «shmuel-(amora)» «rabbi-yochanan-b-napacha» True g f ↔ g ∧ ¬f := by
  simp [test,«shmuel-(amora)»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (g f : Prop) :
    ¬test «shmuel-(amora)» «rabbi-yochanan-b-napacha» False g f ∧ ¬test «shmuel-(amora)» «rabbi-yochanan-b-napacha» True g f ↔ f := by
  simp [test,«shmuel-(amora)»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.GlowingCoalDispute
