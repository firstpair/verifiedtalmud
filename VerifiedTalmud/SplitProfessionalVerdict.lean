import VerifiedTalmud.Catalog

namespace Talmud.SplitProfessionalVerdict
open Catalog

/- SOURCE: Bava Kamma 99b:18–19.
MODELING: Test the two dimensions of Rav's reported decision. Fault is a hypothetical sufficient basis for compensation, not inferred from the item's status. -/

def verdict (p : Person) (unfit : Prop) (pays : Prop) := p=rav ∧ unfit ∧ ¬pays

def basis (pays : Prop) (professionalFault : Prop) := professionalFault → pays

theorem noAutomaticTransfer (unfit : Prop) (pays : Prop) : verdict rav unfit pays → ¬(unfit → pays) := by
  unfold verdict at *
  grind

theorem locatingTheMissingPremise (unfit : Prop) (pays : Prop) (professionalFault : Prop) : verdict rav unfit pays → basis pays professionalFault → ¬professionalFault ∧ ¬(unfit → professionalFault) := by
  unfold verdict basis at *
  grind

end Talmud.SplitProfessionalVerdict
