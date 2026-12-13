import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 69b:8-9. Rabbah bar Avuha and Rav Naḥman bar Yitzḥak reverse which verse supports one observance across several Sabbaths.
MODEL: Count a positive run under the two readings and use a flag for the plural wording, without inferring the operative case from grammar alone.
-/
namespace Talmud.ReversedSabbathVerses
open Catalog

def test (v : Person) (p : Prop) (n c : Nat) := 0<n ∧ ((v=«rabbah-b-avuha» ∧ ((p ∧ c=n) ∨ (¬p ∧ c=1))) ∨ (v=«rav-nahman-b-yitzhak» ∧ ((¬p ∧ c=n) ∨ (p ∧ c=1))))

theorem criterion (p : Prop) (n c : Nat) :
    test «rabbah-b-avuha» p n c ↔ test «rav-nahman-b-yitzhak» (¬p) n c := by
  simp [test,«rabbah-b-avuha»,«rav-nahman-b-yitzhak»] at * <;> grind

theorem boundary (p : Prop) (n c d : Nat) (h : test «rabbah-b-avuha» p n c) (k : test «rav-nahman-b-yitzhak» p n d) :
    c+d=n+1 ∧ (c=d ↔ n=1) := by
  simp [test,«rabbah-b-avuha»,«rav-nahman-b-yitzhak»] at * <;> grind

end Talmud.ReversedSabbathVerses
