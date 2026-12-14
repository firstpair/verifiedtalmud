import VerifiedTalmud.Catalog

namespace Talmud.BurialAndCustom
open Catalog

/- SOURCE: Sanhedrin 46b:10–12.
MODELING: In the proposed replies to Shapur distinguish proof from practice and proof from a command. Custom is the suggested common alternative for both examples. Do not attribute an answer to the silent respondent. -/

def question (p : Person) (duty : Prop) (custom : Prop) (patriarchs : Prop) := p=«king-shapur» ∧ (patriarchs → duty ∨ custom)

def second (p : Person) (duty : Prop) (custom : Prop) (mosesCase : Prop) := p=«moses» ∧ (mosesCase → duty ∨ custom)

theorem sharedAlternative  : question «king-shapur» False True True ∧ second «moses» False True True := by
  unfold question second at *
  grind

theorem whatFurtherEvidenceMustDo (duty : Prop) (custom : Prop) (patriarchs : Prop) (mosesCase : Prop) : question «king-shapur» duty custom patriarchs → second «moses» duty custom mosesCase → ¬custom → (patriarchs ∨ mosesCase) → duty := by
  unfold question second at *
  grind

end Talmud.BurialAndCustom
