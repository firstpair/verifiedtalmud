import VerifiedTalmud.Catalog

namespace Talmud.WitnessChallengeTarget
open Catalog

/- SOURCE: Jerusalem Talmud Makkot 1:7:2.
MODELING: Combine Hoshaia's restriction to a challenge against the witnesses themselves with Eleazar's absence of a warning prerequisite. Test these two features only. -/

def target (person : Prop) (content : Prop) := person ∧ ¬content

def additional (person : Prop) (content : Prop) (warning : Prop) := person ∧ ¬content ∧ warning

def reported (p : Person) (person : Prop) (content : Prop) := p=«rabbi-elazar-b-pedat» ∧ person ∧ ¬content

theorem disputedRequirement (person : Prop) (content : Prop) (warning : Prop) : reported «rabbi-elazar-b-pedat» person content ∧ ¬additional person content warning ↔ target person content ∧ ¬warning := by
  unfold target additional reported at *
  grind

theorem warningCannotRepairTarget (person : Prop) (content : Prop) : content → ¬reported «rabbi-elazar-b-pedat» person content ∧ ¬additional person content True := by
  unfold additional reported at *
  grind

end Talmud.WitnessChallengeTarget
