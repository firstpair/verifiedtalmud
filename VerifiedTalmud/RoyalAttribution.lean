import VerifiedTalmud.Catalog
/-! Shabbat 56b:9–11. SOURCE: Rabbi Yose's contrast between
credit and blame. MODEL: the cited installations are already gone
if the predecessors removed all and nothing was rebuilt between.
Distinguish that auxiliary premise from the rhetorical parallel. -/
namespace Talmud.RoyalAttribution
open Catalog

def standing (first second : Person) (original removed rebuilt : Nat) :=
  if first = «asa» ∧ second = «yehoshafat» then original - removed + rebuilt else original

def later (king : Person) (available : Nat) :=
  king = «josiah» ∧ available > 0

theorem residual (n r b : Nat) :
    later «josiah» (standing «asa» «yehoshafat» n r b) ↔ r<n ∨ 0<b := by
  simp [later,standing]
  omega

theorem complete (n r : Nat) (h : n≤r) :
    ¬ later «josiah» (standing «asa» «yehoshafat» n r 0) := by
  rw [residual]
  omega

theorem rebuild (n b : Nat) :
    later «josiah» (standing «asa» «yehoshafat» n n b) ↔ 0<b := by
  simp [residual]

def analogy (teacher early late : Person) (built cleared : Bool) :=
  teacher = «rabbi-yose-b-chalafta» ∧ early = «king-solomon» ∧ late = «josiah» ∧ (built = cleared)

theorem transfer (built cleared : Bool) (n : Nat)
    (h : analogy «rabbi-yose-b-chalafta» «king-solomon» «josiah» built cleared)
    (action : cleared = true → later «josiah» (standing «asa» «yehoshafat» n n 0)) :
    built = false := by
  simp [analogy] at h
  cases cleared
  · exact h
  · exact False.elim (complete n n (by omega) (action rfl))

theorem needAnalogy (n : Nat) :
    ∃ b c, (c=true → later «josiah» (standing «asa» «yehoshafat» n n 0)) ∧
      b=true ∧ ¬ analogy «rabbi-yose-b-chalafta» «king-solomon» «josiah» b c := by
  exact ⟨true,false,by simp [analogy]⟩

theorem attribution (a b : Bool) (h : analogy «rabbi-yose-b-chalafta» «king-solomon» «josiah» a b) :
    (a=false ∨ b=false) ↔ ¬(a=true ∨ b=true) := by
  simp [analogy] at h
  subst a
  cases b <;> simp

end Talmud.RoyalAttribution
