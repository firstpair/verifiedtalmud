import VerifiedTalmud.Catalog

namespace Talmud.AhabLetters
open Catalog

/- SOURCE: Sanhedrin 102b:9–10.
MODELING: Yohanan puts twenty-two regnal years alongside twenty-two letters. Test an exact correspondence as an interpretation of this comparison only. -/

def comparison (p : Person) (letters : Nat) := p=«rabbi-yochanan-b-napacha» ∧ letters=22

def reign (p : Person) (years : Nat) := p=«ahab» ∧ years=22

theorem noSurplus (years : Nat) (letters : Nat) (additional : Nat) : comparison «rabbi-yochanan-b-napacha» letters → reign «ahab» years → years+additional=letters → additional=0 := by
  unfold comparison reign at *
  grind

theorem expandedAlphabet (years : Nat) (letters : Nat) (additional : Nat) : comparison «rabbi-yochanan-b-napacha» letters → reign «ahab» years → letters+additional-years=additional ∧ (years<letters+additional ↔ 0<additional) := by
  unfold comparison reign at *
  grind

end Talmud.AhabLetters
