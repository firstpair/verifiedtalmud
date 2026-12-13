import VerifiedTalmud.Catalog

namespace Talmud.FlourOwnership
open Catalog

/- SOURCE: Jerusalem Talmud Avodah Zarah 3:5:5.
MODELING: For the stated fine flour compare the ownership distinction with the proposed rule prohibiting both. Do not merge ordinary use and sacred use. -/

def ownership (own : Prop) (barred : Prop) := barred ↔ own

def eitherOwner (own : Prop) (barred : Prop) := (own → barred) ∧ (¬own → barred)

theorem discriminatingInput (own : Prop) (barred : Prop) : ownership own barred → (¬eitherOwner own barred ↔ ¬own) := by
  unfold ownership eitherOwner at *
  grind

theorem attributionFromPermission (own : Prop) (barred : Prop) : ownership own barred ∨ eitherOwner own barred → ¬barred → ownership own barred ∧ ¬own ∧ ¬eitherOwner own barred := by
  unfold ownership eitherOwner at *
  grind

end Talmud.FlourOwnership
