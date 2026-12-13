import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 67b:2. Eliezer includes the beam even without an all-contents clause.
MODEL: Measure the beam and other disputed movables in additive value units. Keep the undisputed fixed items outside this subtotal.
-/
namespace Talmud.OlivePressBeam
open Catalog

def included (v : Option Person) (all : Bool) (beam other : Nat) :=
  if all then beam+other else if v=some «rabbi-eliezer-b-hyrcanus» then beam else 0

theorem gap (a : Bool) (b o : Nat) :
    included (some «rabbi-eliezer-b-hyrcanus») a b o ≠ included none a b o ↔ a=false ∧ 0<b := by
  cases a <;> simp [included] <;> omega

theorem increment (b o : Nat) :
    included (some «rabbi-eliezer-b-hyrcanus») true b o - included (some «rabbi-eliezer-b-hyrcanus») false b o + b = included none true b o - included none false b o := by
  simp [included] <;> omega

end Talmud.OlivePressBeam
