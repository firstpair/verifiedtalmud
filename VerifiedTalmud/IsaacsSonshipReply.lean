import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 89b:4. Isaac invokes the earlier divine designation of Israel as a son when challenged about their sin.
MODEL: Separate the historical designation from persistence through wrongdoing. Do not infer a judgment from kinship.
-/
namespace Talmud.IsaacsSonshipReply
open Catalog

def test (v : Person) (prior sinned revoked current : Prop) := v=«isaac» ∧ prior ∧ sinned ∧ (¬revoked → current)

theorem criterion (p s r c : Prop) :
    test «isaac» p s r c ∧ ¬c ↔ p ∧ s ∧ r ∧ ¬c := by
  simp [test] at * <;> grind

theorem boundary (r : Prop) :
    (∀ c : Prop, test «isaac» True True r c → c) ↔ ¬r := by
  constructor
  · intro h q
    exact h False (by simp [test,q])
  · intro h c k
    simp [test,h] at k <;> grind

end Talmud.IsaacsSonshipReply
