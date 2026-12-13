import VerifiedTalmud.Catalog

namespace Talmud.MarriageStanding
open Catalog
set_option autoImplicit false

/-! SOURCE distinguish the child's general classification and
eligibility for priestly marriage in the stated case of a daughter. -/
def reading (via : Person) (general priestly : Prop) :=
  (via = «rabbi-shimon-b-yehudah» ∨ via = «rav») ∧ general ∧ ¬priestly

theorem failure (g p : Prop) :
    reading «rabbi-shimon-b-yehudah» g p ↔ ¬(g → p) := by
  simp [reading]

theorem agreement (g p u v : Prop)
    (h : reading «rabbi-shimon-b-yehudah» g p)
    (k : reading «rav» u v) :
    (g ↔ u) ∧ (p ↔ v) ∧ ¬(g ↔ v) := by
  unfold reading at h k
  grind

theorem pooled (R : Person → Prop → Prop → Prop)
    (contains : ∀ g p, reading «rabbi-shimon-b-yehudah» g p →
      R «rabbi-shimon-b-yehudah» g p)
    (agrees : ∀ g p, reading «rav» g p → R «rav» g p) :
    ¬(∀ via g p, R via g p → g → p) ∧
      (∃ g p, R «rav» g p ∧ R «rabbi-shimon-b-yehudah» g p) := by
  have a := contains True False ⟨.inl rfl,trivial,id⟩
  have b := agrees True False ⟨.inr rfl,trivial,id⟩
  exact ⟨fun h => h _ _ _ b trivial,True,False,b,a⟩

end Talmud.MarriageStanding
