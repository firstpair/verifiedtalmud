import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bikkurim 3:3:7. Rabbi Yose ben Abun’s report follows the distinction between ordinary honor and the occasional arrival of those performing commandments.
MODEL: Compare the ordinary no-loss condition with the infrequent occasion exception. Model whether cost bars standing, not every requirement to rise.
-/
namespace Talmud.OccasionalHonorException
open Catalog

def test (v : Person) (u o : Prop) (c : Nat) := v=«rebbi-yose-b-rebbu-abun» ∧ (c=0 ∨ (u ∧ o))

theorem criterion (o : Prop) (c : Nat) :
    test «rebbi-yose-b-rebbu-abun» True o c ∧ ¬test «rebbi-yose-b-rebbu-abun» False o c ↔ o ∧ 0<c := by
  simp [test] at * <;> grind

theorem boundary (u : Prop) (c : Nat) :
    (test «rebbi-yose-b-rebbu-abun» u True c ↔ test «rebbi-yose-b-rebbu-abun» u False c) ↔ ¬u ∨ c=0 := by
  simp [test] at * <;> grind

end Talmud.OccasionalHonorException
