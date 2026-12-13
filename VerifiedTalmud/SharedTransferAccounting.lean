import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 2a:1-6. The mishna assigns liability only to an individual performing both stages of the transfer.
MODEL: Classify completed transfers by sole performer or shared performance. Count liabilities across separate cases.
-/
namespace Talmud.SharedTransferAccounting
open Catalog

def ledger (inside outside shared transfers liabilities : Nat) := transfers=inside+outside+shared ∧ liabilities=inside+outside

theorem criterion (i o s t l : Nat) (h : ledger i o s t l) :
    t-l=s ∧ ledger o i s t l := by
  simp [ledger] at * <;> grind

theorem boundary (t l : Nat) :
    ledger 2 2 4 t l ↔ t=8 ∧ l=4 := by
  simp [ledger] at * <;> grind

end Talmud.SharedTransferAccounting
