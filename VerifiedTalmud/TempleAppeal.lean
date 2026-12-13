import VerifiedTalmud.Catalog

namespace Talmud.TempleAppeal
open Catalog

/- SOURCE: Moed Katan 9a:18–19.
MODELING: Rav’s account of Solomon counts twenty-four songs and the separate gates appeal before the successful invocation of David. Count each later appeal once. -/

def orderRule (p : Person) (songs : Nat) (gates : Nat) (david : Nat) := p=«king-solomon» ∧ songs=24 ∧ gates=songs+1 ∧ david=gates+1

def response (p : Person) (david : Nat) (firstAnswer : Nat) := p=«king-david» ∧ firstAnswer=david

theorem numberBeforeResponse (songs : Nat) (gates : Nat) (david : Nat) (firstAnswer : Nat) : orderRule «king-solomon» songs gates david → response «king-david» david firstAnswer → firstAnswer-1=25 := by
  unfold orderRule response at *
  grind

theorem interveningAppeal (songs : Nat) (gates : Nat) (david : Nat) (firstAnswer : Nat) : orderRule «king-solomon» songs gates david → response «king-david» david firstAnswer → songs<gates ∧ gates<firstAnswer ∧ firstAnswer-songs=2 := by
  unfold orderRule response at *
  grind

end Talmud.TempleAppeal
