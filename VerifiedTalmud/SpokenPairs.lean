import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 55a:13. Meir and Judah order the paired numbers differently. Eleazar and Yohanan give different reasons for repeating the first number.
MODEL: One count at a downward step. Distinguish numerical agreement from wording.
-/
namespace Talmud.SpokenPairs
open Catalog

def say (v : Person) (n : Nat) :=
  if v=«rabbi-meir» then (1,n) else (n,1)

theorem collision (n m : Nat) :
    say «rabbi-meir» n = say «rabbi-yehudah-b-ilai» m ↔ n=1 ∧ m=1 := by
  simp [say,«rabbi-meir»,«rabbi-yehudah-b-ilai»]; omega

theorem total (n : Nat) :
    let a := say «rabbi-meir» n
    let b := say «rabbi-yehudah-b-ilai» n
    a.1 + a.2 = b.1 + b.2 := by
  simp [say,«rabbi-meir»,«rabbi-yehudah-b-ilai»]; omega

def passes (v : Person) (correct repeated : Prop) :=
  correct ∧ (v=«rabbi-elazar-b-pedat» ∨ repeated)

theorem omission (c r : Prop) :
    (passes «rabbi-elazar-b-pedat» c r ∧ ¬passes «rabbi-yochanan-b-napacha» c r) ↔ c ∧ ¬r := by
  simp [passes,«rabbi-elazar-b-pedat»,«rabbi-yochanan-b-napacha»]; grind

end Talmud.SpokenPairs
