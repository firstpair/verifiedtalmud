import VerifiedTalmud.Catalog

/-!
SOURCE: Megillah 22a:4. Rav repeats a verse. Samuel divides it.
MODEL: two readers need at least three units each. Whole verses are
read once except for the single boundary intervention.
-/
namespace Talmud.VerseSharing
open Catalog

def feasible (teacher : Person) (n left right : Nat) :=
  3 ≤ left ∧ 3 ≤ right ∧
    ((teacher = «rav» ∧ (left-1) + right = n) ∨
     (teacher = «shmuel-(amora)» ∧ left+right = n+1))

theorem sameLengths (n x y : Nat) :
    feasible «rav» n x y ↔ feasible «shmuel-(amora)» n x y := by
  simp [feasible,«rav»,«shmuel-(amora)»]
  omega

theorem forced (x y : Nat) :
    feasible «rav» 5 x y ↔ x = 3 ∧ y = 3 := by
  simp [feasible,«rav»,«shmuel-(amora)»]
  omega

def teaching (reporter : Person) (need exception : Prop) :=
  reporter = «rabbi-hananya-kara» ∧ (need → exception)

theorem necessity (n : Nat) (permit : Prop)
    (bridge : teaching «rabbi-hananya-kara» (¬∃ a b : Nat, 3≤a ∧ 3≤b ∧ a+b=n) permit)
    (possible : ∃ a b, feasible «shmuel-(amora)» n a b)
    (short : n < 6) : n=5 ∧ permit := by
  obtain ⟨a,b,h⟩ := possible
  simp [feasible,«rav»,«shmuel-(amora)»] at h
  exact ⟨by omega,bridge.2 (by rintro ⟨_,_,_,_,_⟩; omega)⟩

end Talmud.VerseSharing
