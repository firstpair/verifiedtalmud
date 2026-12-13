import VerifiedTalmud.Catalog

namespace Talmud.DisputedTrustDocument
open Catalog

/- SOURCE: Ketubot 19b:1.
MODELING: Use Sheshet son of Idi's argument as two presumptions and a credibility test. The document is not presumed just independently of the signatures. -/

def presumption (p : Person) (signed : Prop) (injustice : Prop) := p=«rav-sheshet-b-rav-idi» ∧ (injustice → ¬signed)

def classification (injustice : Prop) (trust : Prop) := trust → injustice

def acceptance (trust : Prop) (believed : Prop) := believed → trust

theorem signedContradiction (signed : Prop) (injustice : Prop) (trust : Prop) (believed : Prop) : presumption «rav-sheshet-b-rav-idi» signed injustice → classification injustice trust → acceptance trust believed → signed → ¬believed := by
  unfold presumption classification acceptance at *
  grind

theorem whichPremiseFails (signed : Prop) (injustice : Prop) (trust : Prop) (believed : Prop) : presumption «rav-sheshet-b-rav-idi» signed injustice → acceptance trust believed → signed → believed → trust ∧ ¬injustice ∧ ¬classification injustice trust := by
  unfold presumption classification acceptance at *
  grind

end Talmud.DisputedTrustDocument
