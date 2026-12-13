import VerifiedTalmud.Catalog
/-! SOURCE Jerusalem Horayot 2:4:1–2. DISPUTE Yose explains Rabbi’s choice of עליה by a possible additional restriction from מעיני. MODELING Compare necessary conditions only, with the extra restriction represented independently. -/
namespace Talmud.AnalogyScope
open Catalog

def threshold (p : Person) (deliberate inadvertent : Prop) :=
  p = «rabi» ∧ deliberate ∧ inadvertent
def narrower (reader : Person) (d i extra : Prop) :=
  reader = «rabbi-yose-b-chalafta» ∧ threshold «rabi» d i ∧ extra
theorem gap (d i x : Prop) :
    threshold «rabi» d i ∧ ¬narrower «rabbi-yose-b-chalafta» d i x ↔ d ∧ i ∧ ¬x := by
  simp only [threshold,narrower,true_and]
  grind
theorem harmless (d i x : Prop) :
    (threshold «rabi» d i ↔ narrower «rabbi-yose-b-chalafta» d i x) ↔ (d → i → x) := by
  simp only [threshold,narrower,true_and]
  grind
theorem strict : threshold «rabi» True True ∧ ¬narrower «rabbi-yose-b-chalafta» True True False := by simp [threshold,narrower]

end Talmud.AnalogyScope
