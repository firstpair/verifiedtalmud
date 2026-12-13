import VerifiedTalmud.Catalog

namespace Talmud.OrchardMarks
open Catalog

/- SOURCE: Jerusalem Maaser Sheni 5:1:1,3.
MODELING: Rank the ordinary markers in the order of durability
given in the explanation. Treat the handles for isolated trees as
a special marker for orlah following the English supplement. -/

inductive Site where | fourth | orlah | grave deriving DecidableEq
inductive Mark where | earth | shard | lime | handle deriving DecidableEq

def signal (teacher : Person) (s : Site) (isolated : Bool) (m : Mark) :=
  teacher = «rebbi-halaphta-b-shal» ∧
    m = match s with
      | .fourth => .earth
      | .grave => .lime
      | .orlah => if isolated then .handle else .shard

theorem identify (s t : Site) (a b : Bool) (m : Mark)
    (x : signal «rebbi-halaphta-b-shal» s a m)
    (y : signal «rebbi-halaphta-b-shal» t b m) : s = t := by
  cases s <;> cases t <;> cases a <;> cases b <;> simp_all [signal]

theorem isolation (s : Site) :
    (∀ m, signal «rebbi-halaphta-b-shal» s true m ↔
       signal «rebbi-halaphta-b-shal» s false m) ↔ s ≠ .orlah := by
  cases s with
  | orlah =>
    constructor
    · intro h
      have := h .handle
      simp [signal] at this
    · simp
  | _ => simp [signal]

theorem order (earth shard lime : Nat) (h : earth < shard) (k : shard < lime) :
    (∀ other, earth < other → other < lime → other = shard) ↔ lime = earth+2 := by
  constructor
  · intro q
    have := q (earth+1) (by omega) (by omega)
    have := q (lime-1) (by omega) (by omega)
    omega
  · intros
    omega

theorem middle (earth lime : Nat) :
    (∃ shard, earth < shard ∧ shard < lime) ↔ earth+2 ≤ lime := by
  exact ⟨fun ⟨_,h⟩ => by omega,fun h => ⟨earth+1,by omega⟩⟩

end Talmud.OrchardMarks
