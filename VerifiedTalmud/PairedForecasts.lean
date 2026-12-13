import VerifiedTalmud.Catalog

namespace Talmud.PairedForecasts
open Catalog

/- SOURCE: Shabbat 139a:6.
MODELING: Pappa’s two conditional sayings, variables recording continued presence. No assertion of converses or empirical prediction. -/

def report (p : Person) (proud : Prop) (priests : Prop) (judges : Prop) (officers : Prop) := p=«rav-pappa» ∧ (¬proud → ¬priests) ∧ (¬judges → ¬officers)

theorem jointPersistence (proud : Prop) (priests : Prop) (judges : Prop) (officers : Prop) : report «rav-pappa» proud priests judges officers → priests → officers → proud ∧ judges := by
  unfold report at *
  grind

theorem asymmetricEvidence  : report «rav-pappa» True True False False ∧ report «rav-pappa» True True True True := by
  unfold report at *
  grind

end Talmud.PairedForecasts
