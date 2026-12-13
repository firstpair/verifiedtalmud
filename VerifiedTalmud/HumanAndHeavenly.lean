import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 56a:11-12. Meir treats the jug and camel examples as actionable. The Sages retain heavenly liability alone, showing why the four cases are not exhaustive.
MODEL: Count distinct instances of these two examples. The court test omits any amount or allocation of damages.
-/
namespace Talmud.HumanAndHeavenly
open Catalog

def court (v : Option Person) (jug camel : Nat) :=
  if v=some «rabbi-meir» then jug+camel else 0

theorem difference (j c : Nat) :
    court (some «rabbi-meir») j c ≠ court none j c ↔ 0<j ∨ 0<c := by
  simp [court]; omega

theorem information :
    ¬∃ f : Nat → Nat, ∀ j c, f (court none j c)=court (some «rabbi-meir») j c := by
  rintro ⟨f,h⟩; have a:=h 0 0; have b:=h 1 0; simp [court] at a b; omega

end Talmud.HumanAndHeavenly
