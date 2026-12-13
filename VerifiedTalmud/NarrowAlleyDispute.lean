import VerifiedTalmud.Catalog

namespace Talmud.NarrowAlleyDispute
open Catalog

/- SOURCE: Jerusalem Talmud Eruvin 1:2:1.
MODELING: Compare whether the school dispute has observable consequences under the student’s report from Ishmael and Akiva’s reply. Restrict widths to at most ten cubits. -/

def student (p : Person) (width : Nat) (post : Prop) (beam : Prop) := p=«rabbi-yishmael-b-elisha» ∧ 4≤width ∧ width≤10 ∧ (post ∨ beam) ∧ ¬(post ∧ beam)

def reply (p : Person) (width : Nat) (post : Prop) (beam : Prop) := p=Person.akiva ∧ width≤10 ∧ (post ∨ beam) ∧ ¬(post ∧ beam)

theorem additionalDivergence (width : Nat) (post : Prop) (beam : Prop) : reply Person.akiva width post beam ∧ ¬student «rabbi-yishmael-b-elisha» width post beam ↔ width<4 ∧ ¬(post ↔ beam) := by
  unfold student reply at *
  grind

theorem boundaryAgreement (width : Nat) (post : Prop) (beam : Prop) : width≥4 → (student «rabbi-yishmael-b-elisha» width post beam ↔ reply Person.akiva width post beam) := by
  unfold student reply at *
  grind

end Talmud.NarrowAlleyDispute
