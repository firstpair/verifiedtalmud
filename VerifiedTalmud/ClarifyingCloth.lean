import VerifiedTalmud.Catalog
/-! 4:4:7. Compare the stated prerequisites for an actionable allegation. Test clarification separately from the three predicates in Yose son of Bun’s reading. Avoid any assumption that the stated conditions suffice for judgment. -/
namespace Talmud.ClarifyingCloth
open Catalog

def prerequisites (reporter : Person) (married union allegation : Prop) :=
  reporter = «rebbi-yose-b-rebbu-abun» ∧ married ∧ union ∧ allegation
def test (p : Person) (m u a clear : Prop) := prerequisites p m u a ∧ clear

theorem difference (m u a c : Prop) :
    prerequisites «rebbi-yose-b-rebbu-abun» m u a ∧ ¬ test «rebbi-yose-b-rebbu-abun» m u a c ↔ m ∧ u ∧ a ∧ ¬ c := by
  unfold prerequisites test
  unfold prerequisites
  grind

theorem noShortcut (m u a : Prop) (h : ¬m ∨ ¬u ∨ ¬a) :
    ¬ ∃ c : Prop, test «rebbi-yose-b-rebbu-abun» m u a c := by
  unfold test prerequisites
  grind

end Talmud.ClarifyingCloth
