import VerifiedTalmud.Catalog

namespace Talmud.LaterContents
open Catalog
set_option autoImplicit false

/-! Compare only the five examples in the Mishnah. Attachments and
other conditions of liability are held fixed across the statements. -/
inductive Host where | pit | dump | dovecote | tree | field
  deriving DecidableEq
def growth (h : Host) := h = .tree ∨ h = .field
def contents (voice : Option Person) (h : Host) (present : Prop) :=
  present ∨ (voice = some «rabbi-yose-b-chalafta» ∧ growth h)

theorem dispute (h : Host) (present : Prop) :
    (contents (some «rabbi-yose-b-chalafta») h present ∧ ¬contents none h present) ↔
    (h = .tree ∨ h = .field) ∧ ¬present := by
  simp [contents,growth]
  grind

theorem timing_identifiable (h : Host) :
    ((contents (some «rabbi-yose-b-chalafta») h True ↔
      contents (some «rabbi-yose-b-chalafta») h False)) ↔ growth h := by
  simp [contents]

theorem equivalent_hosts (a b : Host) :
    (∀ present, contents (some «rabbi-yose-b-chalafta») a present ↔
      contents (some «rabbi-yose-b-chalafta») b present) ↔ (growth a ↔ growth b) := by
  constructor
  · intro h
    simpa [contents] using h False
  · intro h p
    simp [contents,h]

theorem host_blind_impossible :
    ¬∃ f : Prop → Prop, ∀ h p, f p ↔ contents (some «rabbi-yose-b-chalafta») h p := by
  rintro ⟨f,k⟩
  have a := k .dovecote False
  have b := k .tree False
  simp [contents,growth] at a b
  exact a b

end Talmud.LaterContents
