import VerifiedTalmud.Catalog

namespace Talmud.CombinedSpeech
open Catalog

/- SOURCE: Jerusalem Talmud Shevuot 3:10:3.
MODELING: Use Yohanan’s separate grounds and Lakish’s common ground. Count independent instances consisting of a single act or one of each in the combined case. -/

def count (p : Person) (single paired : Nat) := if p=«rabbi-yochanan-b-napacha» then single+2*paired else single+paired

theorem difference (s n : Nat) : count «rabbi-yochanan-b-napacha» s n-count «rabbi-shimon-b-lakish» s n=n := by
  have ne : «rabbi-shimon-b-lakish» ≠ «rabbi-yochanan-b-napacha» := by decide
  simp [count,ne]; omega

theorem agree (s n : Nat) : count «rabbi-yochanan-b-napacha» s n=count «rabbi-shimon-b-lakish» s n ↔ n=0 := by
  have ne : «rabbi-shimon-b-lakish» ≠ «rabbi-yochanan-b-napacha» := by decide
  simp [count,ne] <;> omega

end Talmud.CombinedSpeech
