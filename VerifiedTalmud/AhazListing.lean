import VerifiedTalmud.Catalog

namespace Talmud.AhazListing
open Catalog

/- SOURCE: Jerusalem Talmud Sanhedrin 10:1:12.
MODELING: The objection takes royal listing to imply a share in the world to come. Bar Qappara gives shame as an alternative explanation for Ahaz’s listing. This tests the inference only, without historical or theological judgment. -/

def compatible (teacher king : Person) (listed share shame : Prop) :=
  teacher = «bar-kappara» ∧ king = «ahaz» ∧
  (listed → share ∨ shame) ∧ ¬share

theorem required (l s : Prop) :
    (∃ h, compatible «bar-kappara» «ahaz» l h s) ↔ (l → s) := by
  constructor
  · rintro ⟨h,e⟩
    unfold compatible at e
    grind
  · intro h
    exact ⟨False, by unfold compatible; grind⟩

theorem objection (l h s : Prop)
    (e : compatible «bar-kappara» «ahaz» l h s) : (l → h) ↔ ¬l := by
  unfold compatible at e
  grind

end Talmud.AhazListing
