import VerifiedTalmud.Catalog

namespace Talmud.DualDesignation
open Catalog
set_option autoImplicit false

/-! Temurah 25b:17–18, 26a:1–4. SOURCE: substitution language,
burnt offering first, peace offering second. The first designation
always applies in these examples. The issue is whether both apply. -/
inductive Reading where | first | intention
def authority : Reading → Person
  | .first => «rabbi-meir»
  | .intention => «rabbi-yose-b-chalafta»

inductive Words where | successive | conditional | repeated
  deriving DecidableEq

/-- The intent flag is relevant only for the repeated wording. -/
def both (v : Reading) (w : Words) (initial : Prop) :=
  w = .conditional ∨ w = .repeated ∧ v = .intention ∧ initial

theorem dispute (v u : Reading)
    (h : authority v = «rabbi-meir») (k : authority u = «rabbi-yose-b-chalafta»)
    (w : Words) (i : Prop) :
    (¬ (both v w i ↔ both u w i)) ↔ w = .repeated ∧ i := by
  cases v <;> cases u <;> cases w <;>
    simp [both,authority,«rabbi-meir»,«rabbi-yose-b-chalafta»] at *

theorem unanimous (w : Words) (i : Prop) :
    (∀ v, both v w i) ↔ w = .conditional := by
  constructor
  · intro h
    simpa [both] using h .first
  · exact fun h _ => Or.inl h

theorem irreversible (w : Words) (i : Prop) :
    (∀ v, ¬ both v w i) ↔ w = .successive ∨ w = .repeated ∧ ¬ i := by
  constructor
  · intro h
    have k := h .intention
    cases w <;> simp [both] at *
    assumption
  · intro h v
    cases w <;> simp [both] at *
    grind

theorem words_alone (v : Reading) :
    (∃ rule : Words → Prop, ∀ w i, rule w ↔ both v w i) ↔
      authority v = «rabbi-meir» := by
  constructor
  · rintro ⟨rule,h⟩
    have k := (h .repeated True).symm.trans (h .repeated False)
    cases v <;> simp [both,authority] at *
  · intro h
    refine ⟨fun w => w = .conditional,?_⟩
    cases v <;> simp [both,authority,«rabbi-meir»,«rabbi-yose-b-chalafta»] at *

theorem distinguish_forms (w : Words) (i : Prop) :
    (∀ v, both v w i ↔ both v .repeated True) ↔
    (w = .repeated ∧ i) := by
  constructor
  · intro h
    have x := h .first
    have y := h .intention
    cases w <;> simp [both] at *
    assumption
  · rintro ⟨rfl,h⟩ v
    simp [h]

theorem later_reconsideration (i : Prop) :
    (∀ v, both v .repeated i ↔ both v .successive True) ↔ ¬ i := by
  constructor
  · intro h
    simpa [both] using h .intention
  · intro h v
    simp [both,h]

end Talmud.DualDesignation
