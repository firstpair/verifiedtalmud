import VerifiedTalmud.Catalog

namespace Talmud.DamaArgument
open Catalog
set_option autoImplicit false

/- Two levels of argument: a proposed textual warrant and a public
   exception to that warrant. No practical or medical judgment. -/
def warrant (speaker casePerson : Person) (lifeVerse publicAct : Prop) :=
  speaker = «rabbi-yishmael-b-elisha» ∧ casePerson = «yaakov-of-the-village-of-sekhanya» ∧
  lifeVerse ∧ ¬publicAct

theorem scope (v p : Prop) :
    v ∧ ¬warrant «rabbi-yishmael-b-elisha» «yaakov-of-the-village-of-sekhanya» v p ↔
      v ∧ p := by
  simp [warrant]
  grind

theorem insufficient (v : Prop) (h : v) :
    ∃ a b : Prop, warrant «rabbi-yishmael-b-elisha» «yaakov-of-the-village-of-sekhanya» v a ∧
    ¬warrant «rabbi-yishmael-b-elisha» «yaakov-of-the-village-of-sekhanya» v b := by
  exact ⟨False,True,by simp [warrant,h]⟩

end Talmud.DamaArgument
