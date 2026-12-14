import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Metzia 10:2:3. Justus reports the division of the roof materials.
Jacob and Abbahu report two specifications for the covering.
MODEL: compare quantities as costs, with no assumption about actual tariffs.
-/

namespace Talmud.RoofLayers
open Catalog

def covering (reporter : Person) (laundry : Prop) (medium heavy cost : Nat) : Prop :=
  (reporter = «rabbi-yaakov-b-acha» ∧ cost = heavy) ∨
  (reporter = «rabbi-abahu» ∧ ((laundry ∧ cost = heavy) ∨ (¬laundry ∧ cost = medium)))

theorem agreement (l : Prop) (m h a b : Nat)
    (ha : covering «rabbi-yaakov-b-acha» l m h a)
    (hb : covering «rabbi-abahu» l m h b) :
    a = b ↔ l ∨ m = h := by
  simp [covering, «rabbi-yaakov-b-acha», «rabbi-abahu»] at ha hb
  grind

def split (reporter : Person) (logs planks top lower upper : Nat) : Prop :=
  reporter = «rebbi-justus» ∧ lower = logs + planks ∧ upper = top

theorem burden (x y m h a b u v : Nat) (l : Prop) (premium : m < h)
    (ha : covering «rabbi-yaakov-b-acha» l m h a)
    (hb : covering «rabbi-abahu» l m h b)
    (s : split «rebbi-justus» x y a u v) :
    u + v - (x + y + b) = if m = b then h - m else 0 := by
  simp [covering, «rabbi-yaakov-b-acha», «rabbi-abahu»] at ha hb
  unfold split at s
  split <;> grind

theorem sharedShift (x y a u v share : Nat)
    (s : split «rebbi-justus» x y a u v) (joint : x + y = 2*share) :
    u + v = share + (share + a) ∧ u - share = (share + a) - v := by
  unfold split at s
  omega

theorem ambiguousBill (x y medium heavy u v : Nat)
    (s : split «rebbi-justus» x y heavy u v) (premium : medium < heavy) :
    (∃ share : Nat, x+y = 2*share ∧ v = medium + share ∧ share < u) ↔
      x+y = 2*(heavy-medium) := by
  unfold split at s
  constructor
  · rintro ⟨share, _, _, _⟩
    omega
  · intro eq
    exact ⟨heavy-medium, eq, by omega, by omega⟩

end Talmud.RoofLayers
