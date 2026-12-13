import VerifiedTalmud.Catalog

namespace Talmud.CommonNotice
open Catalog
set_option autoImplicit false

def objection (p : Person) (ordinary lineage : Prop) :=
  p = «rav-sama-b-rav-yirmeya» ∧ ¬ordinary ∧ lineage

def uniformRule (ordinary lineage : Prop) := ordinary ↔ lineage

theorem complete (a b : Prop) (h : ¬a) :
    ¬objection «rav-sama-b-rav-yirmeya» a b ↔ uniformRule a b := by
  simp [objection,uniformRule,h]

theorem independence :
    ∃ a b : Prop, ¬a ∧ objection «rav-sama-b-rav-yirmeya» a b ∧ ¬uniformRule a b := by
  exact ⟨False,True,by simp [objection,uniformRule]⟩

end Talmud.CommonNotice
