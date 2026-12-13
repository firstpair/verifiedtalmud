import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Kamma 2:1:2. Immi on a held vessel and one resting lawfully
in the street. Compare Eleazar's domain-independent half rule.
MODEL: results in doubled money units, on a public road only.
-/
namespace Talmud.StreetVessels
open Catalog

def award (v : Person) (held : Prop) (loss twice : Nat) :=
  (v = «rebbi-immi» ∧ ((held ∧ twice=loss) ∨ (¬held ∧ twice=0))) ∨
  (v = «rabbi-elazar-b-pedat» ∧ twice=loss)

theorem distinction (p : Prop) (n x y : Nat)
    (a : award «rebbi-immi» p n x)
    (b : award «rabbi-elazar-b-pedat» p n y) :
    (x ≠ y ↔ ¬p ∧ n>0) ∧ (x ≠ y → y-x=n) := by
  simp [award,«rebbi-immi»,«rabbi-elazar-b-pedat»] at *
  grind

theorem heldOnly (h r x y : Nat) (a : award «rebbi-immi» True h x)
    (b : award «rebbi-immi» False r y) :
    x+y=h ∧ (x+y=h+r ↔ r=0) := by
  simp [award,«rebbi-immi»,«rabbi-elazar-b-pedat»] at *
  omega

theorem totalInsufficient (n : Nat) (p : 0<n) :
    ¬∃ f : Nat → Nat, ∀ h r, h+r=n → award «rebbi-immi» True h (f (h+r)) := by
  rintro ⟨f,t⟩
  have a := t n 0 (by omega)
  have b := t 0 n (by omega)
  simp [award,«rebbi-immi»,«rabbi-elazar-b-pedat»] at a b
  omega

end Talmud.StreetVessels
