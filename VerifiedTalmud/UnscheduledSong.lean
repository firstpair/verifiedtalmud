import VerifiedTalmud.Catalog

namespace Talmud.UnscheduledSong
open Catalog

/- SOURCE: Arakhin 12a:3–5.
MODELING: Model the reply as a challenge to inferring service from a song on the platform. Assume a service song matches the day's assignment. Resh Lakish allows song apart from an offering. -/

def schedule (service : Prop) (scheduled : Prop) := service → scheduled

def outside (p : Person) (platform : Prop) (service : Prop) (song : Prop) := p=«rabbi-shimon-b-lakish» ∧ platform ∧ song ∧ ¬service

theorem mismatchOnThePlatform (platform : Prop) (service : Prop) (scheduled : Prop) (song : Prop) : schedule service scheduled → platform → song → ¬scheduled → outside «rabbi-shimon-b-lakish» platform service song := by
  unfold schedule outside at *
  grind

theorem limitOfExclusion (platform : Prop) (service : Prop) (scheduled : Prop) (song : Prop) : outside «rabbi-shimon-b-lakish» platform service song → schedule service scheduled → ¬scheduled → ¬(platform ∧ song → service) := by
  unfold schedule outside at *
  grind

end Talmud.UnscheduledSong
