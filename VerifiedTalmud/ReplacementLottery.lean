import VerifiedTalmud.Catalog

namespace Talmud.ReplacementLottery
open Catalog
set_option autoImplicit false

/- Hanan supplies a pairing, but says nothing explicit about a new lot. -/
def consistent (speaker : Person) (retained draw : Prop) :=
  (speaker = «chanan-the-egyptian» ∧ retained) ∨
  (speaker = «shimon-bar-yochai» ∧ retained ∧ ¬draw)

theorem gap (r d : Prop) :
    (consistent «chanan-the-egyptian» r d ∧ ¬consistent «shimon-bar-yochai» r d)
    ↔ r ∧ d := by
  have h : «chanan-the-egyptian» ≠ «shimon-bar-yochai» := by decide
  unfold consistent
  grind

theorem insufficient :
    ¬∃ infer : Prop → Prop, ∀ r d, consistent «chanan-the-egyptian» r d → (infer r ↔ d) := by
  rintro ⟨f,h⟩
  exact (h True False (.inl ⟨rfl,trivial⟩)).mp ((h True True (.inl ⟨rfl,trivial⟩)).mpr trivial)

theorem joint (r d : Prop) (h : consistent «shimon-bar-yochai» r d) :
    consistent «chanan-the-egyptian» r d ∧ ¬d := by
  have hn : «shimon-bar-yochai» ≠ «chanan-the-egyptian» := by decide
  unfold consistent at *
  grind

end Talmud.ReplacementLottery
