import VerifiedTalmud.Catalog

/-!
SOURCE: Bekhorot 22b:1-2. Rabbi Eliezer treats the lifted se’a as the very one that fell in.
MODEL: One se’a among one hundred others. Compare this attribution with what volume conservation alone forces, allowing each se’a to be divided into equal parts.
-/
namespace Talmud.ScoopIdentity
open Catalog

def test (v : Person) (parts lifted : Nat) := v=«rabbi-eliezer-b-hyrcanus» ∧ lifted=parts
def ledger (parts lifted left : Nat) := lifted+left=parts ∧ lifted≤parts ∧ left≤100*parts

theorem separation (p l r : Nat) (h : ledger p l r) :
    test «rabbi-eliezer-b-hyrcanus» p l ↔ r=0 := by
  simp [test,ledger] at * <;> omega

theorem alternatives (p : Nat) (h : 0<p) :
    ∃ l r, ledger p l r ∧ ¬test «rabbi-eliezer-b-hyrcanus» p l ∧ ledger p r l ∧ test «rabbi-eliezer-b-hyrcanus» p r := by
  exact ⟨0,p,by simp [ledger,test]; omega⟩

end Talmud.ScoopIdentity
