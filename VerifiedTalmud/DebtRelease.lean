import VerifiedTalmud.Catalog
/-! 36a:11–14. Separate the Torah obligation in Rabbi’s account from any rabbinic obligation. The signature provision gives alternatives and is not a complete validity test. -/
namespace Talmud.DebtRelease
open Catalog

def tied (teacher : Person) (land debts : Prop) := teacher = «rabi» ∧ (land → debts) ∧ (¬ land → ¬ debts)

theorem linked (l d : Prop) (h : tied «rabi» l d) : d ↔ l := by
  exact ⟨fun yes => Classical.byContradiction (fun no => h.2.2 no yes), h.2.1⟩

def reply (speaker : Person) (l d : Prop) := speaker = «abaye» ∧ tied «rabi» l d ∧ ¬ l

theorem noConflict (l d : Prop) (h : reply «abaye» l d) : ¬ d := by
  exact fun yes => h.2.2 ((linked l d h.2.1).mp yes)

def signedBy (founder : Person) (judges witnesses : Prop) := founder = «hillel» ∧ (judges ∨ witnesses)

theorem alternate (j w : Prop) (absent : ¬ j) : signedBy «hillel» j w ↔ w := by
  simp [signedBy,absent]

end Talmud.DebtRelease
