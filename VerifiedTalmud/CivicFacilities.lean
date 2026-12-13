import VerifiedTalmud.Catalog

namespace Talmud.CivicFacilities
open Catalog

/- SOURCE: Jerusalem Talmud Kiddushin 4:12:3.
MODELING: Interpret Rav’s negative list conservatively as condemning a town without any of the three facilities. Contrast the stronger distributive reading. Treat the vegetable garden objection as independently sufficient in both extensions. -/

def excluded (p : Person) (doctor bath court garden strictReading : Prop) :=
 p=rav ∧ (¬garden ∨ (¬doctor ∧ ¬bath ∧ ¬court) ∨ (strictReading ∧ ¬(doctor ∧ bath ∧ court)))

theorem gap (d b c g : Prop) : excluded rav d b c g True ∧ ¬excluded rav d b c g False ↔ g ∧ (d ∨ b ∨ c) ∧ ¬(d ∧ b ∧ c) := by
  unfold excluded at *
  grind

theorem garden (d b c : Prop) : excluded rav d b c False True ∧ ¬excluded rav d b c True True ↔ d ∧ b ∧ c := by
  unfold excluded at *
  grind

end Talmud.CivicFacilities
