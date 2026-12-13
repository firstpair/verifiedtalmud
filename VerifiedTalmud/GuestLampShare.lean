import VerifiedTalmud.Catalog

namespace Talmud.GuestLampShare
open Catalog

/- SOURCE: Shabbat 23a:3.
MODELING: Rav Sheshet includes a guest in the obligation. For Rabbi Zeira's two settings, consider only a share with the host and lighting at home on his behalf. Model participation as required if the guest has no other coverage. Marriage by itself is not a lighting condition. -/

def duty (p : Person) (guest : Prop) := p=«rav-sheshet» ∧ guest

def routes (p : Person) (homeLight : Prop) (hostShare : Prop) (covered : Prop) := p=«rav-zera» ∧ (covered ↔ homeLight ∨ hostShare)

def needsShare (guest : Prop) (homeLight : Prop) := guest ∧ ¬homeLight

theorem uncoveredObligation (guest : Prop) (homeLight : Prop) (hostShare : Prop) (covered : Prop) : duty «rav-sheshet» guest → routes «rav-zera» homeLight hostShare covered → (¬covered ↔ needsShare guest homeLight ∧ ¬hostShare) := by
  unfold duty routes needsShare at *
  grind

theorem householdAlternative (guest : Prop) (homeLight : Prop) (hostShare : Prop) (covered : Prop) : duty «rav-sheshet» guest → routes «rav-zera» homeLight hostShare covered → ¬hostShare → (covered ↔ ¬needsShare guest homeLight) ∧ (covered ↔ homeLight) := by
  unfold duty routes needsShare at *
  grind

end Talmud.GuestLampShare
