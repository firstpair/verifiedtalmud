import VerifiedTalmud.MixedAdmissions
import VerifiedTalmud.Catalog

namespace Talmud.TransferredOaths
open Catalog MixedAdmissions

/- SOURCE: Shevuot 41a:1–3.
MODELING: Reuse the two versions of the rabbinic inducement oath. Track the transfer option for an existing oath, separately from the requirement to swear. Mar bar Rav Ashi’s view permits transfer of the Torah category as well. -/

def canTransfer (p : Person) (torah : Prop) (v : Version) (prior : Prop) :=
  (torah ∧ p = «mar-b-rav-ashi») ∨ (¬torah ∧ inducement v prior)

theorem robust (t a : Prop) :
    (∀ v, canTransfer «mar-b-rav-ashi» t v a) ↔ t ∨ a := by
  by_cases k : t
  · simp [canTransfer,k]
  · simp [canTransfer,k,all_witnesses]

theorem variation (t a : Prop) (v : Version) (h : reporter v = some «rav-haviva») :
    (canTransfer «mar-b-rav-ashi» t .first a ∧ ¬canTransfer «mar-b-rav-ashi» t v a)
      ↔ ¬t ∧ ¬a := by
  cases v <;> simp [reporter,canTransfer,inducement] at *
  <;> grind

theorem noIdentification (a : Prop) (h : a) :
    ¬∃ f : Prop → Prop, ∀ t, f (∀ v, canTransfer «mar-b-rav-ashi» t v a) ↔ t := by
  rintro ⟨f,k⟩
  have b := k False
  have c := k True
  rw [robust] at b c
  simp [h] at b c
  contradiction

end Talmud.TransferredOaths
