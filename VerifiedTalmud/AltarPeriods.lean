import VerifiedTalmud.Catalog

namespace Talmud.AltarPeriods
open Catalog
set_option autoImplicit false

def profile (p : Person) (early late positive negative severe : Prop) :=
  p = «shimon-bar-yochai» ∧ (positive ↔ early ∨ late) ∧ (negative ↔ late) ∧ (severe ↔ early ∧ late)

theorem recover (e l a b c : Prop) (h : profile «shimon-bar-yochai» e l a b c) :
    (e ↔ (a ∧ ¬b) ∨ c) ∧ (l ↔ b) := by
  unfold profile at h
  grind

theorem attainable (a b c : Prop) :
    (∃ e l, profile «shimon-bar-yochai» e l a b c) ↔ (c → b) ∧ (b → a) := by
  constructor
  · rintro ⟨e,l,h⟩
    unfold profile at h
    grind
  · intro h
    refine ⟨(a ∧ ¬b) ∨ c,b,?_⟩
    unfold profile
    grind

end Talmud.AltarPeriods
