import VerifiedTalmud.Catalog
/-! 10b:8–10. Rav Yosef identifies Asshur here with Seleucia. Treat the example as one of place names, not as a reference to the person Asshur. Compare a requirement of contemporaneity with one allowing anticipation. -/
namespace Talmud.AsshurAnalogy
open Catalog

def anticipation (source : Person) (mention referent : Nat) := source = «rav-yosef-b-chiyya» ∧ mention < referent
def contemporary (mention referent : Nat) := referent ≤ mention

theorem counterexample (m r : Nat) (h : anticipation «rav-yosef-b-chiyya» m r) : ¬ contemporary m r := by
  exact Nat.not_le_of_lt h.2

theorem exampleOnly (m r : Nat) (h : anticipation «rav-yosef-b-chiyya» m r) :
    ∃ a b c d, anticipation «rav-yosef-b-chiyya» a b ∧ ¬ anticipation «rav-yosef-b-chiyya» c d ∧ c < a+1 := by
  exact ⟨m,r,m,m,h, fun e => (Nat.lt_irrefl m) e.2,Nat.lt_succ_self _⟩

end Talmud.AsshurAnalogy
