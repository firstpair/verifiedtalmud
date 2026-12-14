import VerifiedTalmud.Catalog

namespace Talmud.ResponsibilityAndTitle
open Catalog

/- SOURCE: Yevamot 66b:1–4.
MODELING: Restrict to full responsibility including depreciation. Use Safra’s distinction of liability from ownership. The rental example lacks full responsibility. Do not determine actual title from eligibility. -/

def basis (p : Person) (accountable : Prop) (eligible : Prop) := p=«rav-safra» ∧ (accountable → eligible)

def stronger (accountable : Prop) (title : Prop) := accountable → title

def challenge (accountable : Prop) (title : Prop) := ¬title ∧ accountable

theorem titleGap (accountable : Prop) (title : Prop) (eligible : Prop) : challenge accountable title → basis «rav-safra» accountable eligible → eligible ∧ ¬stronger accountable title := by
  unfold basis stronger challenge at *
  grind

theorem rentalLimit (accountable : Prop) (title : Prop) : ¬accountable → basis «rav-safra» accountable False ∧ stronger accountable title := by
  unfold basis stronger at *
  grind

end Talmud.ResponsibilityAndTitle
