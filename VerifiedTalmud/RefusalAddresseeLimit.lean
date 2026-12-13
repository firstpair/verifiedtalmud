import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 12a:5-6. Samuel’s restriction on the co-wife is narrowed by his teaching about another brother.
MODEL: Track the rejected attempt to forbid both women to another brother. Assume permission for the one who refused there extends to her co-wife. No converse or universal permission for the addressee.
-/
namespace Talmud.RefusalAddresseeLimit
open Catalog

def test (v : Person) (o p c : Prop) := v=«shmuel-(amora)» ∧ ((o → p) ∧ (o ∧ p → c))

theorem criterion (o p c : Prop) (h : test «shmuel-(amora)» o p c) (q : ¬c) :
    ¬o ∧ ¬test «shmuel-(amora)» True p c := by
  simp [test] at * <;> grind

theorem boundary (o p c : Prop) (h : test «shmuel-(amora)» o p c) (q : ¬p) :
    test «shmuel-(amora)» o p True ∧ test «shmuel-(amora)» o p False := by
  simp [test] at * <;> grind

end Talmud.RefusalAddresseeLimit
