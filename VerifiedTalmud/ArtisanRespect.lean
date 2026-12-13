import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 54b:7. Yohanan distinguishes first-fruit bearers from scholars while tradespeople are working. Hana the money changer gives the scholar case in 54b:5. See 54b:8 for an alternative motive.
MODEL: Two possible sufficient reasons for the first-fruit exception. No assumptions about overlapping roles.
-/
namespace Talmud.ArtisanRespect
open Catalog

def conduct (v : Person) (firstFruits : Bool) (honor encouragement : Prop) :=
  v = «rabbi-yochanan-b-napacha» ∧ firstFruits = true ∧ (honor ∨ encouragement)

def observed (worker : Person) (honor encouragement : Prop) :=
  worker = «rabbi-chana-petoraah» ∧ ¬ conduct «rabbi-yochanan-b-napacha» false honor encouragement

theorem motives (h e : Prop) :
    (observed «rabbi-chana-petoraah» h e ∧ conduct «rabbi-yochanan-b-napacha» true h e)
      ↔ h ∨ e := by
  simp [observed,conduct]

theorem indistinguishable (visitors : Bool) :
    conduct «rabbi-yochanan-b-napacha» visitors True False ↔
    conduct «rabbi-yochanan-b-napacha» visitors False True := by
  simp [conduct]

theorem alternative :
    ∃ h e, observed «rabbi-chana-petoraah» h e ∧ conduct «rabbi-yochanan-b-napacha» true h e ∧ ¬ h := by
  exact ⟨False,True,by simp [observed,conduct]⟩

end Talmud.ArtisanRespect
