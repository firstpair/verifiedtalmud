import VerifiedTalmud.Catalog

namespace Talmud.RebuildOption
open Catalog
set_option autoImplicit false

/- if rebuilding is barred, this owner will not begin. Permission
   is distinct both from compliance and from the outcome. -/
def reason (speaker : Person) (mayRebuild begins danger : Prop) :=
  speaker = «rabbi-yochanan-b-napacha» ∧ (¬mayRebuild → ¬begins) ∧ (¬begins → danger)

theorem foreclosure (r b d : Prop) (h : reason «rabbi-yochanan-b-napacha» r b d) :
    (¬r → d) ∧ (¬d → b ∧ r) := by
  unfold reason at h
  grind

theorem not_guaranteed (d : Prop) :
    ∃ b, reason «rabbi-yochanan-b-napacha» True b d := by
  exact ⟨True,rfl,fun h => h,fun h => False.elim (h trivial)⟩

theorem observable (r d : Prop) :
    (∃ b, reason «rabbi-yochanan-b-napacha» r b d) ↔ r ∨ d := by
  constructor
  · rintro ⟨b,h⟩
    have := (foreclosure r b d h).1
    grind
  · rintro (h | h)
    · exact ⟨True,rfl,fun n => False.elim (n h),fun k => False.elim (k trivial)⟩
    · exact ⟨False,rfl,fun _ => id,fun _ => h⟩

end Talmud.RebuildOption
