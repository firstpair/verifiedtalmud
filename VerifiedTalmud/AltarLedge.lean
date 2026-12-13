import VerifiedTalmud.Catalog

/-!
SOURCE: Sukkah 49a:1. Yosei bar Yehuda adds the surrounding ledge to four required features.
MODEL: Count intact features among the initial four. Only the listed structural requirements are tested.
-/
namespace Talmud.AltarLedge
open Catalog

def passes (v : Option Person) (intact : Nat) (ledge : Prop) :=
  intact=4 ∧ (v=some «rabbi-yose-b-yehudah» → ledge)

theorem distinction (n : Nat) (l : Prop) :
    passes none n l ∧ ¬passes (some «rabbi-yose-b-yehudah») n l ↔ n=4 ∧ ¬l := by
  simp [passes] <;> grind

theorem repair (n k : Nat) (h : n+k≤4) (l : Prop) :
    passes (some «rabbi-yose-b-yehudah») (n+k) l ↔ k=4-n ∧ l := by
  simp [passes]; by_cases a:l <;> simp [a] <;> omega

end Talmud.AltarLedge
