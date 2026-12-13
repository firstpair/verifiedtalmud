import VerifiedTalmud.Catalog

namespace Talmud.OfferingSpecification
open Catalog

/- SOURCE: Yevamot 83b:13–15.
MODELING: For the two categories at issue model Rabbi Eliezer's exclusion when the sex of the offering is specified, contrasted with birds. Universal denotes the stronger reading challenged by Rav Hisda. -/

def rule (p : Person) (specified : Prop) (excluded : Prop) := p=Person.eliezer ∧ (excluded ↔ specified)

def challenge (p : Person) (excluded : Prop) (universal : Prop) := p=«rav-chisda» ∧ (universal → ¬excluded)

theorem counterexampleToExtension (specified : Prop) (excluded : Prop) (universal : Prop) : rule Person.eliezer specified excluded → challenge «rav-chisda» excluded universal → specified → ¬universal := by
  unfold rule challenge at *
  grind

theorem birdEvidenceInsufficient (specified : Prop) (excluded : Prop) : rule Person.eliezer specified excluded → ¬specified → challenge «rav-chisda» excluded True ∧ challenge «rav-chisda» excluded False := by
  unfold rule challenge at *
  grind

end Talmud.OfferingSpecification
