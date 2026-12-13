import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Avodah Zarah 1:9:5. The account of Rabban Gamliel’s blessing distinguishes inadvertent sight and praise of the Creator.
MODEL: Treat the two objections independently. Test whether both can be answered by unavoidable sight u and a blessing addressed to the Creator c. Let a and b toggle the objections to deliberate looking and personal commendation.
-/
namespace Talmud.GamlielBlessingContext
open Catalog

def test (v : Person) (a b u c : Prop) := v=«rabban-gamliel» ∧ ((a → u) ∧ (b → c))

theorem criterion (u c : Prop) :
    test «rabban-gamliel» True False u c ∧ test «rabban-gamliel» False True u c ↔ test «rabban-gamliel» True True u c := by
  simp [test] at * <;> grind

theorem boundary (u c : Prop) :
    (test «rabban-gamliel» True False u c ∨ test «rabban-gamliel» False True u c) ∧ ¬test «rabban-gamliel» True True u c ↔ ¬(u ↔ c) := by
  simp [test] at * <;> grind

end Talmud.GamlielBlessingContext
