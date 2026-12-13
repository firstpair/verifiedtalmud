import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 35b:2-5. Yose rejects leniency for doubtful immersion involving a lighter impurity.
MODEL: Count unresolved cases only, comparing the anonymous distinction with Yose. Do not assume the anonymous position is personally Meir’s.
-/
namespace Talmud.DoubtfulBaths
open Catalog

def strict (v : Option Person) (severe light : Nat) :=
  severe+if v=some «rabbi-yose-b-chalafta» then light else 0

theorem recover (s l : Nat) :
    strict (some «rabbi-yose-b-chalafta») s l-strict none s l=l := by
  simp [strict]

theorem reclassify (s l n : Nat) (_h : n≤l) :
    strict (some «rabbi-yose-b-chalafta») (s+n) (l-n)=strict (some «rabbi-yose-b-chalafta») s l ∧ strict none (s+n) (l-n)-strict none s l=n := by
  simp [strict]; omega

end Talmud.DoubtfulBaths
