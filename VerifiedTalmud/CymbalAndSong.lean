import VerifiedTalmud.Catalog
/-! SOURCE Tamid 33b:9–10. MODELING Count signals after Ben Arza’s cue only. Each completed song section adds one blast and one bow. The English three-section gloss is a separate instance. -/
namespace Talmud.CymbalAndSong
open Catalog

def eachSection : List String := ["על", "כל", "פרק", "תקיעה", "ועל", "כל", "תקיעה", "השתחויה"]

inductive Event where | cue | sectionEnd | blast | bow
open Event
inductive Liturgy : Person → List Event → Nat → Prop where
  | beginSong : Liturgy «ben-arza» [cue] 0
  | step {p xs n} : Liturgy p xs n → Liturgy p (xs ++ [sectionEnd,blast,bow]) (n+1)
theorem counts (p : Person) (xs : List Event) (n : Nat) (h : Liturgy p xs n) :
    p = «ben-arza» ∧ xs.length = 1+3*n := by
  induction h with
  | beginSong => exact ⟨rfl,rfl⟩
  | step _ ih =>
    refine ⟨ih.1,?_⟩
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
theorem unique (xs : List Event) (n m : Nat) (h : Liturgy «ben-arza» xs n) (k : Liturgy «ben-arza» xs m) :
    n = m := by
  have := (counts _ _ _ h).2
  have := (counts _ _ _ k).2
  omega
theorem extend (n : Nat) : ∃ xs, Liturgy «ben-arza» xs n := by
  induction n with
  | zero => exact ⟨_,.beginSong⟩
  | succ n ih =>
    obtain ⟨xs,h⟩ := ih
    exact ⟨_,.step h⟩
theorem three (xs : List Event) (n : Nat) (h : Liturgy «ben-arza» xs n) :
    xs.length = 10 ↔ n = 3 := by
  have := (counts _ _ _ h).2
  omega

end Talmud.CymbalAndSong
