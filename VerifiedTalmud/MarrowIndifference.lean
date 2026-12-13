import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 95a:4-7. Isi ben Yehuda uses the bone clause to cover bones with and without marrow.
MODEL: Count the two categories of bones subject to the rule, without counting separate liabilities.
-/
namespace Talmud.MarrowIndifference
open Catalog

def test (v : Person) (marrow empty covered : Nat) := v=«issi-b-yehudah» ∧ covered=marrow+empty

theorem criterion (m e c : Nat) (h : test «issi-b-yehudah» m e c) :
    (m<c ∧ e<c) ↔ 0<m ∧ 0<e := by
  simp [test] at * <;> grind

theorem boundary (m e c k : Nat) (h : test «issi-b-yehudah» m e c) :
    test «issi-b-yehudah» (m-k) (e+k) c ↔ k≤m := by
  simp [test] at * <;> grind

end Talmud.MarrowIndifference
