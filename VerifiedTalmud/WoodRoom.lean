import VerifiedTalmud.Catalog

namespace Talmud.WoodRoom
open Catalog

/- SOURCE: Jerusalem Shekalim 6:1:1.
MODELING: Model one complete round per participating household.
Use thirteen ordinary stops and a fourteenth for the two named
households. The reported tradition supplies the reason for the
extra stop and is not a claim about the actual location of the Ark. -/

def practice (p : Person) (n : Nat) :=
  (p = «rabban-gamliel» ∨ p = «rabbi-hanina-segan-hakohanim») ∧ n = 14

def tally (ordinary extra : Nat) := 13*ordinary + 14*extra

theorem equivalentCounts (x y : Nat)
    (a : practice «rabban-gamliel» x)
    (b : practice «rabbi-hanina-segan-hakohanim» y) :
    x = y ∧ x - 13 = 1 := by
  unfold practice at *
  omega

theorem decomposition (rounds total : Nat) :
    (∃ a b, a+b = rounds ∧ tally a b = total) ↔
      13*rounds ≤ total ∧ total ≤ 14*rounds := by
  constructor
  · rintro ⟨a,b,h,g⟩
    unfold tally at g
    omega
  · intro h
    exact ⟨14*rounds-total,total-13*rounds,by omega,by unfold tally; omega⟩

theorem recover (a b : Nat) :
    tally a b - 13*(a+b) = b := by
  unfold tally
  omega

theorem namedRounds (g h ordinary : Nat) (x y : Nat)
    (a : practice «rabban-gamliel» x)
    (b : practice «rabbi-hanina-segan-hakohanim» y) :
    13*ordinary + x*g + y*h = tally ordinary (g+h) := by
  rw [a.2,b.2]
  unfold tally
  omega

theorem lostIdentity (x y : Nat)
    (a : practice «rabban-gamliel» x)
    (b : practice «rabbi-hanina-segan-hakohanim» y)
    (g h g' h' : Nat) :
    (x*g + y*h = x*g' + y*h') ↔ g+h = g'+h' := by
  rw [a.2,b.2]
  omega

theorem ordinaryAmbiguity (a b : Nat) :
    (∃ c d, c < a ∧ tally a b = tally c d) ↔ 14 ≤ a := by
  constructor
  · rintro ⟨c,d,h,e⟩
    unfold tally at e
    omega
  · intro h
    exact ⟨a-14,b+13,by omega,by unfold tally; omega⟩

end Talmud.WoodRoom
