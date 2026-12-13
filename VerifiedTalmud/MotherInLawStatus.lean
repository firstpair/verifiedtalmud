import VerifiedTalmud.Catalog

namespace Talmud.MotherInLawStatus
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 15:8:1.
MODELING: Restrict to the mother-in-law in the reported case. Compare her two permissions under Tarfon and Aqiva with those that a single settled marital status would give, assuming no independent entitlement to terumah. -/

def eat (p : Person) := p=«rabbi-tarfon»
def consistent (p : Person) (widowed : Prop) :=
  (widowed ↔ False) ∧ (¬widowed ↔ eat p)

theorem tarfon (w : Prop) : consistent «rabbi-tarfon» w ↔ ¬w := by
  unfold consistent eat; grind

theorem caution : ¬∃ w : Prop, consistent Person.akiva w := by
  have h : Person.akiva ≠ «rabbi-tarfon» := by decide
  unfold consistent eat; grind

end Talmud.MotherInLawStatus
