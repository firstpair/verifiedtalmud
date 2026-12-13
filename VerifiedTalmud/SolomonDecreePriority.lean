import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 14b:7. Samuel’s account locates the handwashing ordinance already in Solomon’s time.
MODEL: Model the chronological objection to a later claim of first institution. Earlier scope is an explicit premise. The answer beginning at the end of this paragraph is not supplied.
-/
namespace Talmud.SolomonDecreePriority
open Catalog

def test (v w : Person) (s : Prop) (a b : Nat) := v=«shmuel-(amora)» ∧ w=«king-solomon» ∧ ((s → b≤a))

theorem criterion (a b : Nat) (h : a<b) :
    test «shmuel-(amora)» «king-solomon» False a b ∧ ¬test «shmuel-(amora)» «king-solomon» True a b := by
  simp [test,«shmuel-(amora)»,«king-solomon»] at * <;> grind

theorem boundary (a b c : Nat) (h : test «shmuel-(amora)» «king-solomon» True a b) (q : a≤c) :
    test «shmuel-(amora)» «king-solomon» True c b ∧ (c<b → False) := by
  simp [test,«shmuel-(amora)»,«king-solomon»] at * <;> grind

end Talmud.SolomonDecreePriority
