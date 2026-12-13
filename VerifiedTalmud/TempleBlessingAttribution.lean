import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 11b:21-23. Shmuel names Great Love while the attribution of Creator of Light to Resh Lakish is reported as an inference.
MODEL: The flag authorizes use of an inferred identification. Test candidate recitations against the single-blessing condition. Do not convert the inference to direct testimony.
-/
namespace Talmud.TempleBlessingAttribution
open Catalog

def test (v : Person) (i l a : Prop) := (l ∨ a) ∧ ¬(l ∧ a) ∧ (v=«shmuel-(amora)» ∧ a ∨ v=«rabbi-shimon-b-lakish» ∧ i ∧ l)

theorem criterion (i l a : Prop) (h : test «rabbi-shimon-b-lakish» i l a) :
    ¬test «shmuel-(amora)» i l a ∧ test «shmuel-(amora)» i a l := by
  simp [test,«shmuel-(amora)»,«rabbi-shimon-b-lakish»] at * <;> grind

theorem boundary (l a : Prop) :
    test «shmuel-(amora)» True l a ∨ test «rabbi-shimon-b-lakish» True l a ↔ (l ∨ a) ∧ ¬(l ∧ a) := by
  simp [test,«shmuel-(amora)»,«rabbi-shimon-b-lakish»] at * <;> grind

end Talmud.TempleBlessingAttribution
