import VerifiedTalmud.Catalog
/-! SOURCE Tamid 32a:12–13. MODELING An ordered record of successive waypoints stands for the continuous guide on Alexander’s return. A return trace lists them in reverse order. This model permits revisiting the same waypoint. -/
namespace Talmud.ReturnThroughDarkness
open Catalog

def retraces (traveler : Person) (out back : List Nat) :=
  traveler = «alexander» ∧ out.reverse = back
theorem compose (x y a b : List Nat) (h : retraces «alexander» x a) (k : retraces «alexander» y b) :
    retraces «alexander» (x ++ y) (b ++ a) := by
  exact ⟨rfl,by rw [List.reverse_append,h.2,k.2]⟩
theorem recover (x y b : List Nat) (h : retraces «alexander» x b) (k : retraces «alexander» y b) : x = y := by
  have e := congrArg List.reverse (h.2.trans k.2.symm)
  simpa using e
theorem endsAtStart (home last : Nat) (route back : List Nat)
    (h : retraces «alexander» (home :: (route ++ [last])) back) :
    back = last :: (route.reverse ++ [home]) := by
  rw [← h.2]
  simp
theorem countsInsufficient : [1,2,3,4].Perm [1,3,2,4] ∧
    retraces «alexander» [1,2,3,4] [4,3,2,1] ∧ ¬retraces «alexander» [1,2,3,4] [4,2,3,1] :=
  ⟨List.Perm.cons _ (List.Perm.swap _ _ _),⟨rfl,rfl⟩,fun h => (by decide : [4,3,2,1] ≠ [4,2,3,1]) h.2⟩

end Talmud.ReturnThroughDarkness
