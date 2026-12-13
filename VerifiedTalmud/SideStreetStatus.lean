import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 29a:11. Ḥana bar Bizna attributes his error to Meir's rule. The explanation at :12 concerns the status of side streets.
MODEL: Compare classifications only. The public-place exception belongs to the Rabbis, not to Ḥana as legislator.
-/
namespace Talmud.SideStreetStatus
open Catalog

def publicException (reader : Person) (formal busy : Prop) :=
  reader ≠ «rabbi-meir» ∧ (formal ∨ (reader = «rabbi-chana-b-bizna» ∧ busy))

theorem reliance (p b : Prop) :
    publicException «rabbi-chana-b-bizna» p b ∧ ¬p ↔ b ∧ ¬p := by
  simp [publicException, «rabbi-chana-b-bizna», «rabbi-meir»]; grind

theorem difference (p b : Prop) :
    (publicException «rabbi-chana-b-bizna» p b ↔ publicException «rabbi-meir» p b) ↔ ¬p ∧ ¬b := by
  simp [publicException, «rabbi-chana-b-bizna», «rabbi-meir»]

end Talmud.SideStreetStatus
