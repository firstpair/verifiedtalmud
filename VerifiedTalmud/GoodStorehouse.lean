import VerifiedTalmud.Catalog

namespace Talmud.GoodStorehouse
open Catalog

/- SOURCE: Bava Batra 25b:7.
MODELING: Keep Hisda’s two stated implications about the source of rain. Do not turn the combined sufficient conditions into necessary ones. -/

def report (p : Person) (land : Prop) (will : Prop) (goodRain : Prop) := p=«rav-chisda» ∧ (land ∧ will → goodRain) ∧ (¬land → ¬goodRain)

theorem qualificationRecovered (land : Prop) (will : Prop) (goodRain : Prop) : report «rav-chisda» land will goodRain → (goodRain → land) ∧ (land → ¬goodRain → ¬will) := by
  unfold report at *
  grind

theorem remainingCase  : report «rav-chisda» True False True ∧ report «rav-chisda» True False False := by
  unfold report at *
  grind

end Talmud.GoodStorehouse
