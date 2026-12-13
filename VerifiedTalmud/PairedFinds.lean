import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 24a:3. Shimon ben Elazar distinguishes recognition of new vessels and discovery in pairs.
MODEL: Take the listed bundles as units and compare singleton with paired discovery only. Treat prior familiarity as an independent ground for proclamation.
-/
namespace Talmud.PairedFinds
open Catalog

def announce (v : Person) (known pair : Prop) :=
  v=«rabbi-shimon-b-elazar» ∧ (known ∨ pair)

theorem information (k : Prop) :
    ¬(announce «rabbi-shimon-b-elazar» k True ↔ announce «rabbi-shimon-b-elazar» k False) ↔ ¬k := by
  simp [announce]

theorem separation (a b : Prop) :
    announce «rabbi-shimon-b-elazar» (a∨b) True ∧ ¬(announce «rabbi-shimon-b-elazar» a False ∨ announce «rabbi-shimon-b-elazar» b False) ↔ ¬a ∧ ¬b := by
  simp [announce] <;> grind

end Talmud.PairedFinds
