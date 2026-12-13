import VerifiedTalmud.Catalog

namespace Talmud.MalkiyuAttribution
open Catalog

/- SOURCE: Ketubot 61b:4–7.
MODELING: Listed denotes inclusion in the first group credited to Malkiyu. Tannaitic denotes a comment on Mishnah or baraita. Rav Pappa assigns such comments to Malkiya rather than Malkiyu. -/

def enumeration (listed : Prop) (malkiyu : Prop) := malkiyu ↔ listed

def criterion (p : Person) (tannaitic : Prop) (malkiyu : Prop) := p=«rav-pappa» ∧ (malkiyu ↔ ¬tannaitic)

theorem conflictDetector (listed : Prop) (tannaitic : Prop) (malkiyu : Prop) : enumeration listed malkiyu → (¬criterion «rav-pappa» tannaitic malkiyu ↔ (listed ↔ tannaitic)) := by
  unfold enumeration criterion at *
  grind

theorem maidservantsCase (listed : Prop) (tannaitic : Prop) (malkiyu : Prop) : listed → tannaitic → ((enumeration listed malkiyu ∨ criterion «rav-pappa» tannaitic malkiyu) ∧ ¬(enumeration listed malkiyu ∧ criterion «rav-pappa» tannaitic malkiyu)) := by
  unfold enumeration criterion at *
  grind

end Talmud.MalkiyuAttribution
