import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 109b:10. Rabbi Yose bar Hanina distinguishes Adonijah and Absalom by their mothers despite the narrative link.
MODEL: Index mothers by identifiers and represent the proposed linkage by either common maternity or parallel rebellion, without treating either as a general rule of genealogy.
-/
namespace Talmud.AdonijahMaternalContrast
open Catalog

def test (v w : Person) (r : Prop) (a b : Nat) := v=«adoniah» ∧ w=«absalom» ∧ (a=b ∨ r)

theorem criterion (a b : Nat) (d : a≠b) (r : Prop) :
    test «adoniah» «absalom» r a b ↔ r ∧ ¬test «adoniah» «absalom» False a b := by
  simp [test,«adoniah»,«absalom»] at * <;> grind

theorem boundary (a b c : Nat) (r : Prop) (h : test «adoniah» «absalom» r a b) (q : test «adoniah» «absalom» False a c) :
    test «adoniah» «absalom» r c b ∧ (test «adoniah» «absalom» False b c ↔ a=b) := by
  simp [test,«adoniah»,«absalom»] at * <;> grind

end Talmud.AdonijahMaternalContrast
