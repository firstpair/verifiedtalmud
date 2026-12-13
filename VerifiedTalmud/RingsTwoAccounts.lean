import VerifiedTalmud.Catalog

namespace Talmud.RingsTwoAccounts
open Catalog

/- SOURCE: Bava Batra 52a:3–4.
MODELING: Compare the two reports of Rav's advice. Follow means implementing the declaration without further interpretation. Trust and independent plausibility are distinct inputs. -/

def credence (p : Person) (trusted : Prop) (follow : Prop) := p=rav ∧ (follow ↔ trusted)

def estimate (p : Person) (plausible : Prop) (follow : Prop) := p=rav ∧ (follow ↔ plausible)

theorem divergentGrounds (trusted : Prop) (plausible : Prop) (follow : Prop) : ¬(credence rav trusted follow ↔ estimate rav plausible follow) ↔ ¬(trusted ↔ plausible) := by
  unfold credence estimate at *
  grind

theorem commonResponse (trusted : Prop) (plausible : Prop) : (∃ answer : Prop, credence rav trusted answer ∧ estimate rav plausible answer) ↔ (trusted ↔ plausible) := by
  unfold credence estimate
  constructor
  · grind
  · intro h
    exact ⟨trusted,by grind⟩

end Talmud.RingsTwoAccounts
