import VerifiedTalmud.Catalog

namespace Talmud.OffspringExceptions
open Catalog

/- SOURCE: Temurah 30b:10.
MODELING: Restrict to offspring otherwise eligible. Compare Rabbi Eliezer's parental exception with the separate nursing disqualification for an otherwise fit animal. -/

def general (parentBarred : Prop) := parentBarred

def parentTest (p : Person) (parentBarred : Prop) (parentTerefa : Prop) := p=Person.eliezer ∧ parentBarred ∧ ¬parentTerefa

def milkTest (parentBarred : Prop) (nursed : Prop) := parentBarred ∧ ¬nursed

theorem independentExceptions (parentBarred : Prop) (parentTerefa : Prop) (nursed : Prop) : general parentBarred → (¬(parentTest Person.eliezer parentBarred parentTerefa ↔ milkTest parentBarred nursed) ↔ ¬(parentTerefa ↔ nursed)) := by
  unfold general parentTest milkTest at *
  grind

theorem bothExceptions (parentBarred : Prop) (parentTerefa : Prop) (nursed : Prop) : general parentBarred → (¬parentTest Person.eliezer parentBarred parentTerefa ∧ ¬milkTest parentBarred nursed ↔ parentTerefa ∧ nursed) := by
  unfold general parentTest milkTest at *
  grind

end Talmud.OffspringExceptions
