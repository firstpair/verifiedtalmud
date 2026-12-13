import VerifiedTalmud.Catalog

namespace Talmud.TravelerVows
open Catalog

/- SOURCE: Jerusalem Nazir 5:4:1–2. First two travelers only.
Follow the Hebrew pair of opposed identifications. The English starts
with "unless", obscuring the opposition. Preserve both the negative
formulation and the positive gloss of the House of Hillel. -/

def selects (correct actual claim : Bool) := (actual == claim) = correct
def noneBound (p : Person) (test : Bool → Prop) :=
  p = «rabbi-tarfon» ∧ ∀ claim, ¬ test claim

theorem exactlyOne (c a : Bool) :
    selects c a true ↔ ¬ selects c a false := by
  cases c <;> cases a <;> simp [selects]

theorem switched (a claim : Bool) :
    selects true a claim ↔ ¬ selects false a claim := by
  cases a <;> cases claim <;> simp [selects]

theorem neitherExtreme (c a : Bool) :
    ¬ noneBound «rabbi-tarfon» (selects c a) ∧ ¬ (∀ claim, selects c a claim) := by
  have h := exactlyOne c a
  unfold noneBound
  grind

-- Shimon's fallback when identification is unresolved.
inductive Ground where | obligatory | voluntary deriving DecidableEq

def fallback (p : Person) (matchesClaim : Bool) (g : Ground) :=
  p = «shimon-bar-yochai» ∧ g = if matchesClaim then .obligatory else .voluntary

theorem fixedCommitment (a : Bool) :
    (∀ claim, ∃ g, fallback «shimon-bar-yochai» (a == claim) g) ∧
    ¬ noneBound «rabbi-tarfon» (fun claim => ∃ g, fallback «shimon-bar-yochai» (a == claim) g) := by
  have h (b : Bool) : ∃ g, fallback «shimon-bar-yochai» (a == b) g := ⟨_,rfl,rfl⟩
  exact ⟨h,fun k => k.2 true (h true)⟩

theorem noFixedGround :
    ¬ ∃ g, ∀ b, fallback «shimon-bar-yochai» b g := by
  rintro ⟨g,h⟩
  have a := h true
  have b := h false
  simp_all [fallback]

end Talmud.TravelerVows
