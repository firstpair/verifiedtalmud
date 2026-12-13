import VerifiedTalmud.Catalog

namespace Talmud.PartnerAccess
open Catalog

/- SOURCE: Jerusalem Talmud Makkot 2:4:3.
MODELING: Only the civil partnership analogy. Treat the named report as a dependency on shared-courtyard status. Compare explanations after invitation without assigning the earlier inconsistent Ḥanina and Ḥiyya labels. -/

def partnership (via source : Person) (shared acquire object damages : Prop) :=
  via = «rabbi-chiyya» ∧ source = «rabbi-yochanan-b-napacha» ∧
  (shared → acquire ∧ object ∧ damages)

theorem incompatible {shared a b d : Prop}
    (h : partnership «rabbi-chiyya» «rabbi-yochanan-b-napacha» shared a b d)
    (invite : Prop) (transfer : invite → shared) (release : invite → ¬ d) :
    ¬ invite := by
  exact fun i => release i (h.2.2 (transfer i)).2.2

theorem conditional (s a b : Prop) :
    partnership «rabbi-chiyya» «rabbi-yochanan-b-napacha» s a b False ↔ ¬ s := by
  simp [partnership]

theorem noConverse :
    ∃ s a b d, partnership «rabbi-chiyya» «rabbi-yochanan-b-napacha» s a b d ∧
      a ∧ b ∧ d ∧ ¬ s := by
  exact ⟨False,True,True,True,⟨rfl,rfl,fun _ => ⟨trivial,trivial,trivial⟩⟩,trivial,trivial,trivial,id⟩

end Talmud.PartnerAccess
