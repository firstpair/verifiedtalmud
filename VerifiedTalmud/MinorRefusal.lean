import VerifiedTalmud.Catalog
/-! 13:13:3. The reason given for Meir’s exclusion of both procedures, as transmitted by Isaac. No converse about adults. -/
namespace Talmud.MinorRefusal
open Catalog

def report (p : Person) (minor release union : Prop) :=
  (p = «rebbi-isaac-b-rebbi-hiyya-the-scribe1» ∨ p = «rabbi-yochanan-b-napacha» ∨ p = «rabbi-meir») ∧ (minor → ¬ release ∧ ¬ union)

theorem eitherProcedure (m r u : Prop) (h : report «rebbi-isaac-b-rebbi-hiyya-the-scribe1» m r u) (k : r ∨ u) : ¬ m := by
  unfold report at h
  grind

theorem sameRestriction (m r u : Prop) : report «rabbi-yochanan-b-napacha» m r u ↔ report «rabbi-meir» m r u := by
  simp [report]

end Talmud.MinorRefusal
