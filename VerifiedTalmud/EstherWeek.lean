import VerifiedTalmud.Catalog
/-! Megillah 13a:15. SOURCE: Rava reads the seven attendants
as a way for Esther to count the days of the week. MODEL: a repeating
rotation starting at an arbitrary offset. The account does not name
the attendants or tell us the initial alignment. -/
namespace Talmud.EstherWeek
open Catalog

def schedule (via p : Person) (start day maid : Nat) :=
  via=«rava» ∧ p=«esther» ∧ maid=(start+day)%7

theorem unique (s d : Nat) :
    ∃ m, m<7 ∧ schedule «rava» «esther» s d m ∧ ∀ n, schedule «rava» «esther» s d n → n=m := by
  exact ⟨(s+d)%7,by omega,⟨rfl,rfl,rfl⟩,fun n h => h.2.2⟩

theorem recover (s d e m : Nat) (a : schedule «rava» «esther» s d m) :
    schedule «rava» «esther» s e m ↔ d%7=e%7 := by
  simp [schedule] at a ⊢
  omega

theorem week (s d e m : Nat) (a : schedule «rava» «esther» s d m)
    (b : schedule «rava» «esther» s e m) (lt : d<e) : d+7≤e := by
  have := (recover s d e m a).mp b
  omega

theorem next (s d m : Nat) (a : schedule «rava» «esther» s d m) :
    schedule «rava» «esther» s (d+7) m := (recover _ _ _ _ a).mpr (by omega)

theorem offset (d m : Nat) (h : m<7) :
    ∃ s, s<7 ∧ schedule «rava» «esther» s d m := by
  refine ⟨(m+7-d%7)%7,by omega, rfl,rfl,?_⟩
  omega

end Talmud.EstherWeek
