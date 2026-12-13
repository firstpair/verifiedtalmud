import VerifiedTalmud.Catalog
/-! 19b:7. SOURCE Rav Ashi invokes Judah in Tarfon’s name. MODELING distinguish clarity at acceptance from eventual discovery, not other requirements. -/
namespace Talmud.TarfonClarity
open Catalog

def eligible (authority : Person) (clear fulfilled : Prop) :=
  authority = «rabbi-tarfon» ∧ clear ∧ fulfilled

theorem cannotRepair (f g : Prop) : eligible «rabbi-tarfon» False f ↔ eligible «rabbi-tarfon» False g := by
  simp [eligible]

theorem gap (c f : Prop) : f ∧ ¬ eligible «rabbi-tarfon» c f ↔ f ∧ ¬ c := by
  simp [eligible]
  grind

theorem mutualFailure (f : Prop) : ¬ eligible «rabbi-tarfon» False f ∧ ¬ eligible «rabbi-tarfon» False (¬ f) := by
  simp [eligible]

end Talmud.TarfonClarity
