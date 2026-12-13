import VerifiedTalmud.Catalog

namespace Talmud.TowelCustody
open Catalog

/- SOURCE: Shabbat 147b:3.
MODELING: Model the stated window option and Shimon’s home option for one towel as alternative destinations. Distinguish nontransfer to attendants from positive authorization. -/

def ordinary (window : Prop) (attendant : Prop) := window ∧ ¬attendant

def addition (p : Person) (attendant : Prop) (home : Prop) := p=«shimon-bar-yochai» ∧ home ∧ ¬attendant

theorem newDestination (window : Prop) (attendant : Prop) (home : Prop) : addition «shimon-bar-yochai» attendant home ∧ ¬ordinary window attendant ↔ home ∧ ¬window ∧ ¬attendant := by
  unfold ordinary addition at *
  grind

theorem nontransferInsufficient (window : Prop) (attendant : Prop) (home : Prop) : ¬window → ¬home → ¬(ordinary window attendant ∨ addition «shimon-bar-yochai» attendant home) := by
  unfold ordinary addition at *
  grind

end Talmud.TowelCustody
