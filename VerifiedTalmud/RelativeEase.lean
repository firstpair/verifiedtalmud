import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 83b:9-11. Rav and Shmuel compare lowering with throwing after the undisputed cases involving direct access.
MODEL: Rank access as direct, lowering or throwing. Lower rank wins. Rav treats both awkward methods as equal.
-/
namespace Talmud.RelativeEase
open Catalog

def test (v : Person) (direct lowering : Prop) := direct ∨ (v=«shmuel-(amora)» ∧ lowering)

theorem gap (d l : Prop) :
    (test «shmuel-(amora)» d l ∧ ¬test «rav» d l) ↔ ¬d ∧ l := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

theorem upgrade (l : Prop) :
    (test «rav» True l ∧ ¬test «rav» False l ∧ (test «shmuel-(amora)» True l ↔ test «shmuel-(amora)» False l)) ↔ l := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

end Talmud.RelativeEase
