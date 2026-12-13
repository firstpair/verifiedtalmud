import VerifiedTalmud.Catalog

namespace Talmud.DaylightCounterexample
open Catalog

/- SOURCE: Shabbat 86a:7.
MODELING: Compare Rava's dark-house case with the second route attributed to him or Rav Pappa. Test only whether the two examples defeat a general daytime exclusion. -/

def indoor (p : Person) (dark : Prop) := p=rava ∧ dark

def eitherCase (dark : Prop) (scholar : Prop) (covered : Prop) := dark ∨ (scholar ∧ covered)

theorem additionalCases (dark : Prop) (scholar : Prop) (covered : Prop) : eitherCase dark scholar covered ∧ ¬indoor rava dark ↔ ¬dark ∧ scholar ∧ covered := by
  unfold indoor eitherCase at *
  grind

theorem necessaryExclusions (dark : Prop) (scholar : Prop) (covered : Prop) : scholar → (¬eitherCase dark scholar covered ↔ ¬indoor rava dark ∧ ¬covered) := by
  unfold indoor eitherCase at *
  grind

end Talmud.DaylightCounterexample
