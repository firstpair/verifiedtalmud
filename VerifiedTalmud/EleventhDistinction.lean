import VerifiedTalmud.Catalog

/-!
SOURCE: Bekhorot 61a:4. The baraita of Rabbi Yehuda used against the proposed attribution in 61a:2.
MODEL: In the two respects compared, both offerings are eligible themselves but only the peace offering transmits eligibility to a substitute.
-/
namespace Talmud.EleventhDistinction
open Catalog

def admissible (v : Person) (eleventh derivative : Prop) :=
  v = «rabbi-yehudah-b-ilai» ∧ ¬ (eleventh ∧ derivative)

theorem distinction (d : Prop) :
    (admissible «rabbi-yehudah-b-ilai» False d ↔ admissible «rabbi-yehudah-b-ilai» True d)
      ↔ ¬ d := by
  simp [admissible]

theorem noTransmission :
    ¬ (∀ e, admissible «rabbi-yehudah-b-ilai» e False →
      admissible «rabbi-yehudah-b-ilai» e True) := by
  intro h
  simpa [admissible] using h True (by simp [admissible])

end Talmud.EleventhDistinction
