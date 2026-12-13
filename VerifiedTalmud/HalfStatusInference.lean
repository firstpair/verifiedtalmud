import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 45a:18. Rabbah reasons from full servile status to the mixed case.
MODEL: Expose the downward-closure premise on a hypothetical ordered severity scale in half units. Test his local argument alone without anticipating objections.
-/
namespace Talmud.HalfStatusInference
open Catalog

def test (v : Person) (accepted : Nat → Prop) := v=«rabbah-b-nachmani» ∧ accepted 2 ∧ ∀ i j, i≤j → accepted j → accepted i

theorem criterion (a : Nat → Prop) (_h : test «rabbah-b-nachmani» a) :
    a 1 ∧ a 0 := by
  simp [test] at * <;> grind

theorem boundary :
    ¬test «rabbah-b-nachmani» (fun n => n=2) ∧ (fun n : Nat => n=2) 2 := by
  exact ⟨fun h => absurd (h.2.2 1 2 (by decide) rfl) (by decide), rfl⟩

end Talmud.HalfStatusInference
