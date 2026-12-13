import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Avodah Zarah 1:7:2. Rabbi Meir calls theater attendance idolatry. The Sages distinguish offerings from scoffing alone.
MODEL: Ordinary attendance only. Use a pair of flags for prohibition and classification under idolatry. Exclude public interventions and stadium cases.
-/
namespace Talmud.TheaterGrounds
open Catalog

def ruling (v : Option Person) (offering : Prop) : Prop × Prop :=
  (True, v=some «rabbi-meir» ∨ offering)

theorem difference (o : Prop) :
    ruling (some «rabbi-meir») o ≠ ruling none o ↔ ¬o := by
  simp [ruling]

theorem noRecovery :
    ¬∃ f : Prop → Prop, ∀ v o, (ruling v o).1 = (ruling (some «rabbi-meir») o).1 → ((ruling v o).2 ↔ f (ruling v o).1) := by
  rintro ⟨f,h⟩; have a:=h none False rfl; have b:=h (some «rabbi-meir») False rfl; simp [ruling] at a b; grind

end Talmud.TheaterGrounds
