import VerifiedTalmud.Catalog

/-!
SOURCE: Sukkah 44a:3-6. Rav Zevid’s revised report in Rava’s name distinguishes a Torah basis outside the Temple. Abba Shaul derives a Temple willow from the plural.
MODEL: Classify only the reason for seven-day commemoration. The first proposal uses any Torah basis. The revision uses an outside basis. Model this pair of possibilities abstractly.
-/
namespace Talmud.OutlyingMemorial
open Catalog

def seven (reporter : Person) (revised : Bool) (temple outside : Prop) :=
  reporter = «rav-zevid» ∧ (outside ∨ (revised=false ∧ temple))

theorem gap (t o : Prop) :
    seven «rav-zevid» false t o ∧ ¬seven «rav-zevid» true t o ↔ t ∧ ¬o := by
  simp [seven]; grind

theorem insensitive (a b o : Prop) :
    (seven «rav-zevid» true a o ↔ seven «rav-zevid» true b o) ∧ ((seven «rav-zevid» false a o ↔ seven «rav-zevid» false b o) ↔ (o ∨ (a ↔ b))) := by
  simp [seven]; grind

end Talmud.OutlyingMemorial
