import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 9:1:13. Red Abba's additional 515 and the example of Hannah.
MODEL: each layer adds a 500-year interval and 500-year thickness.
These are homiletic quantities, not measurements.
-/
namespace Talmud.PrayerDistance
open Catalog

def height (teacher : Person) (layers total : Nat) :=
  teacher = «red-rebbi-abba» ∧ total = layers*500 + layers*500 + 515

theorem recover (n h : Nat) (r : height «red-rebbi-abba» n h) :
    h / 1000 = n ∧ h % 1000 = 515 := by
  unfold height at r
  omega

theorem noWholeLayer (n h : Nat) (r : height «red-rebbi-abba» n h) :
    ¬∃ m, h = 500*m := by
  unfold height at r
  rintro ⟨m,e⟩
  omega

def whisper (who : Person) (audible heard : Prop) :=
  who = «hannah» ∧ ¬audible ∧ heard

theorem againstRange (limit : Nat) (voice listened : Prop)
    (w : whisper «hannah» voice listened) :
    ∃ n h, height «red-rebbi-abba» n h ∧ ¬ (listened → voice ∨ h ≤ limit) := by
  refine ⟨limit+1,_,⟨rfl,rfl⟩,fun x => ?_⟩
  have := (x w.2.2).resolve_left w.2.1
  omega

end Talmud.PrayerDistance
