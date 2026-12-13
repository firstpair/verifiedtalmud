import VerifiedTalmud.Catalog

/-!
SOURCE: Megillah 23a:2. Ishmael and Akiva give different reader requirements. Rava cites an alternative school report at 23a:4.
MODEL: the inputs count readers on a festival, Yom Kippur and Shabbat respectively. Check actual permitted triples.
-/
namespace Talmud.ReadingPermutations
open Catalog

def baraita (v : Person) (f y s : Nat) :=
  (v = «rabbi-yishmael-b-elisha» ∧ f=5 ∧ y=6 ∧ s=7) ∨
  (v = «rabbi-akiva» ∧ 5≤f ∧ 7≤y ∧ 6≤s)

def school (reporter : Person) (f y s : Nat) :=
  reporter = «rava» ∧ 5≤f ∧ 6≤y ∧ 7≤s

theorem incompatible (f y s : Nat) :
    ¬ (baraita «rabbi-yishmael-b-elisha» f y s ∧ baraita «rabbi-akiva» f y s) := by
  simp [baraita,«rabbi-yishmael-b-elisha»,«rabbi-akiva»]
  omega

theorem additions (f y s : Nat) (h : school «rava» f y s) :
    ¬baraita «rabbi-yishmael-b-elisha» f y s ↔ 18 < f+y+s := by
  simp [school,baraita,«rabbi-yishmael-b-elisha»,«rabbi-akiva»] at *
  omega

theorem overlap (f y s : Nat) :
    (school «rava» f y s ∧ baraita «rabbi-akiva» f y s) ↔
      5≤f ∧ 7≤min y s := by
  simp [school,baraita,«rabbi-yishmael-b-elisha»,«rabbi-akiva»]
  omega

theorem commonTotal (n : Nat) :
    (∃ f y s, f+y+s=n ∧ school «rava» f y s ∧ baraita «rabbi-akiva» f y s) ↔
      19 ≤ n := by
  simp only [overlap]
  constructor
  · rintro ⟨_,_,_,_,_,_⟩
    omega
  · intro h
    exact ⟨n-14,7,7,by omega⟩

end Talmud.ReadingPermutations
