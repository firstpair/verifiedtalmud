import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 118b:13–14,19–22 and 119a:1–2.
MODEL: Work on the passage's whole-year scale, with arbitrary origin.
The joint year is one interval. Do not import separate month counts
from the narrative, or identify an ordinal regnal year with elapsed time
outside this counting convention.
-/

namespace Talmud.SanctuaryYears
open Catalog

structure Chronology where
  endsEli : Nat
  startsSaul : Nat
  endsSamuel : Nat
  startsDavid : Nat
  jerusalem : Nat
  startsSolomon : Nat
  build : Nat

def transition (eli prophet king : Person) (t : Chronology) : Prop :=
  eli = «eli» ∧ prophet = «samuel-(prophet)» ∧ king = «king-saul» ∧
  t.startsSaul = t.endsEli + 10 ∧ t.endsSamuel = t.startsSaul + 1 ∧
  t.startsDavid = t.endsSamuel + 2

def reign (king : Person) (t : Chronology) : Prop :=
  king = «king-david» ∧ t.jerusalem = t.startsDavid + 7 ∧
  t.startsSolomon = t.startsDavid + 40

def foundation (king : Person) (t : Chronology) : Prop :=
  king = «king-solomon» ∧ t.build = t.startsSolomon + 4

theorem jointYear (t : Chronology)
    (h : transition «eli» «samuel-(prophet)» «king-saul» t) :
    t.endsSamuel - t.endsEli = 11 ∧ t.startsDavid - t.startsSaul = 3 ∧
    (t.endsSamuel - t.endsEli) + (t.startsDavid - t.startsSaul) =
      (t.startsDavid - t.endsEli) + 1 := by
  unfold transition at h
  omega

theorem arkInterval (t : Chronology)
    (h : transition «eli» «samuel-(prophet)» «king-saul» t)
    (d : reign «king-david» t) :
    t.jerusalem = t.endsEli + 20 ∧ t.jerusalem = t.endsSamuel + 9 := by
  unfold transition at h
  unfold reign at d
  omega

theorem inferOverlap (years : Nat) (h : 10 + years + 2 + 7 = 20) :
    years = 1 := by
  omega

theorem remainingReign (t : Chronology) (h : reign «king-david» t) :
    t.startsSolomon = t.jerusalem + 33 ∧
    t.startsSolomon - t.jerusalem + 7 = t.startsSolomon - t.startsDavid := by
  unfold reign at h
  omega

theorem afterShiloh (t : Chronology)
    (h : transition «eli» «samuel-(prophet)» «king-saul» t)
    (d : reign «king-david» t) (s : foundation «king-solomon» t) :
    t.build = t.endsEli + 57 ∧ t.build = t.endsSamuel + 46 := by
  have a := arkInterval _ h d
  have b := remainingReign _ d
  unfold foundation at s
  omega

theorem changeOrigin (t u : Chronology)
    (ht : transition «eli» «samuel-(prophet)» «king-saul» t)
    (dt : reign «king-david» t) (st : foundation «king-solomon» t)
    (hu : transition «eli» «samuel-(prophet)» «king-saul» u)
    (du : reign «king-david» u) (su : foundation «king-solomon» u) :
    t.build + u.endsEli = u.build + t.endsEli := by
  have a := afterShiloh _ ht dt st
  have b := afterShiloh _ hu du su
  omega

theorem shiloh (t : Chronology)
    (h : transition «eli» «samuel-(prophet)» «king-saul» t)
    (d : reign «king-david» t) (s : foundation «king-solomon» t) (n : Nat) :
    40 + 14 + n + (t.build - t.endsEli) = 480 ↔ n = 369 := by
  have a := afterShiloh _ h d s
  omega

def wilderness (builder : Person) (preparation standing : Nat) : Prop :=
  builder = «moses» ∧ preparation = 1 ∧ preparation + standing = 40

theorem missingYear (first tent : Nat) (h : wilderness «moses» first tent) :
    tent = 39 ∧ tent + 14 + 369 + 57 = 479 ∧
    first + tent + 14 + 369 + 57 = 480 := by
  unfold wilderness at h
  omega

end Talmud.SanctuaryYears
