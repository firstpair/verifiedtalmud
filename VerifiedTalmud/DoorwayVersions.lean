import VerifiedTalmud.Catalog

namespace Talmud.DoorwayVersions
open Catalog

/- SOURCE: Sukkah 7a:7–10.
MODELING: Two adjacent walls are given. Compare three formulations attributed to Rava, with doorway and expansive handbreadth as independent remedies. Retain the explicit reply without identifying which Kahana spoke. -/

inductive Version where | door | either | both
open Version

def passes (p : Person) (v : Version) (frame strip : Prop) :=
  p = rava ∧ match v with
    | door => frame
    | either => frame ∨ strip
    | both => frame ∧ strip

theorem between (d s : Prop) :
    (passes rava both d s → passes rava door d s) ∧
    (passes rava door d s → passes rava either d s) := by
  exact ⟨fun h => ⟨rfl,h.2.1⟩,fun h => ⟨rfl,Or.inl h.2⟩⟩

theorem separating (d s : Prop) :
    (passes rava either d s ∧ ¬ passes rava both d s) ↔ ¬ (d ↔ s) := by
  simp [passes]
  <;> grind

theorem identifies (v : Version) :
    (passes rava v True False ∧ ¬ passes rava v False True) ↔ v = door := by
  cases v <;> simp [passes]

theorem conduct (v : Version) :
    passes rava v True True ∧ ¬ passes rava v False False := by
  cases v <;> simp [passes]

end Talmud.DoorwayVersions
