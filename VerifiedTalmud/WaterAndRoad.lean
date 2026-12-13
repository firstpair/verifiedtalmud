import VerifiedTalmud.Catalog

namespace Talmud.WaterAndRoad
open Catalog

/- SOURCE: Bava Kamma 61a:10–11.
MODELING: Compare the same width measured in cubits under the stated watercourse exemption and the road measure attributed by Rava to Rabbi Eliezer. Each applies in its own case. -/

def water (width : Nat) := 8≤width

def road (p : Person) (width : Nat) := p=Person.eliezer ∧ 16≤width

theorem comparativeExemption (width : Nat) : ¬(water width ↔ road Person.eliezer width) ↔ 8≤width ∧ width<16 := by
  unfold water road at *
  grind

theorem scalingRelation (width : Nat) : road Person.eliezer (2*width) ↔ water width := by
  unfold water road at *
  grind

end Talmud.WaterAndRoad
