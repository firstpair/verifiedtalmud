import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 111a:17. Rabbi Akiva is said to have assumed the exchange concerned external remainders while his interlocutor replied on those premises.
MODEL: Model external wording caused by the initial assumption or by actual external scope. Do not derive the ruling itself.
-/
namespace Talmud.ExternalRemainderReply
open Catalog

def test (v : Person) (a s e : Prop) := v=«rabbi-akiva» ∧ ((e ↔ a ∨ s))

theorem criterion (a e : Prop) :
    test «rabbi-akiva» a True e ∧ test «rabbi-akiva» a False e ↔ a ∧ e := by
  simp [test] at * <;> grind

theorem boundary (a s : Prop) (q : test «rabbi-akiva» a s True) :
    ¬test «rabbi-akiva» False s True ↔ a ∧ ¬s := by
  simp [test] at * <;> grind

end Talmud.ExternalRemainderReply
