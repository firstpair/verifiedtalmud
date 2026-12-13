import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 10b:12. Rabban Yohanan ben Zakkai commends Rabbi Nehunya’s grouping of charity and kindness together rather than splitting them across clauses.
MODEL: Assign each term to one of two clauses. Test the reason given for preferring that parse, without inferring a general moral judgment.
-/
namespace Talmud.NehunyaPreferredReading
open Catalog

def test (v w : Person) (c k x : Prop) := v=«rabban-yochanan-b-zakkai» ∧ w=«rabbi-nehunya-b-hakanah» ∧ (c ∧ k ∧ ¬x)

theorem criterion (c k x : Prop) :
    ¬test «rabban-yochanan-b-zakkai» «rabbi-nehunya-b-hakanah» c k x ∧ test «rabban-yochanan-b-zakkai» «rabbi-nehunya-b-hakanah» c True x ↔ c ∧ ¬k ∧ ¬x := by
  simp [test,«rabban-yochanan-b-zakkai»,«rabbi-nehunya-b-hakanah»] at * <;> grind

theorem boundary (c k x : Prop) :
    test «rabban-yochanan-b-zakkai» «rabbi-nehunya-b-hakanah» c k x ∨ test «rabban-yochanan-b-zakkai» «rabbi-nehunya-b-hakanah» k c x ↔ c ∧ k ∧ ¬x := by
  simp [test,«rabban-yochanan-b-zakkai»,«rabbi-nehunya-b-hakanah»] at * <;> grind

end Talmud.NehunyaPreferredReading
