import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 3:9:3. Johanan reports Halaphta's series of cases. A separate discussion tests collusion against documentary invalidity.
MODEL: outsider versus brother and daughter versus co-wife, then two competing explanations of a blocked claim.
-/
namespace Talmud.DefectiveDeeds
open Catalog

def remains (v : Person) (daughter outside : Prop) :=
  v = «rebbi-halaphta-from-haifa» ∧
    ((daughter ∧ outside) ∨ (¬daughter ∧ ¬outside))

theorem switchRoles (d o : Prop) :
    (remains «rebbi-halaphta-from-haifa» d o ↔
      ¬remains «rebbi-halaphta-from-haifa» (¬d) o) ∧
    (remains «rebbi-halaphta-from-haifa» d o ↔
      remains «rebbi-halaphta-from-haifa» (¬d) (¬o)) := by
  simp [remains]
  grind

theorem noRoleOnly :
    ¬ ∃ f : Prop → Prop, ∀ d o, remains «rebbi-halaphta-from-haifa» d o ↔ f d := by
  rintro ⟨f,h⟩
  have a := h True True
  have b := h True False
  simp [remains] at a b
  grind

def explains (v : Person) (collusion invalid : Prop) :=
  (v = «rebbi-bisna» ∧ collusion) ∨ (v = «rabbi-abun-jerusalem» ∧ invalid)

theorem countercase {X : Type} (c i : X → Prop) :
    ((∀ x, explains «rabbi-abun-jerusalem» (c x) (i x)) ∧
      ¬∀ x, explains «rebbi-bisna» (c x) (i x)) ↔ (∀ x, i x) ∧ ∃ x, ¬c x := by
  simp [explains,«rebbi-bisna»,«rabbi-abun-jerusalem»]

end Talmud.DefectiveDeeds
