import VerifiedTalmud.Catalog

namespace Talmud.GoldenTable
open Catalog

/- SOURCE: Shabbat 116b:7–8.
MODELING: Use the Gemara’s examples as independent exceptions. Gold removes the dignity concern, cold removes the spoilage concern. Compare only the stated rationales. -/

def spoilage (p : Person) (cold : Prop) := p=«rav-yosef-b-chiyya» ∧ ¬cold

def dignity (p : Person) (gold : Prop) := p=rava ∧ ¬gold

theorem goldWitness (gold : Prop) (cold : Prop) : spoilage «rav-yosef-b-chiyya» cold ∧ ¬dignity rava gold ↔ gold ∧ ¬cold := by
  unfold spoilage dignity at *
  grind

theorem weatherWitness (gold : Prop) (cold : Prop) : dignity rava gold ∧ ¬spoilage «rav-yosef-b-chiyya» cold ↔ cold ∧ ¬gold := by
  unfold spoilage dignity at *
  grind

end Talmud.GoldenTable
