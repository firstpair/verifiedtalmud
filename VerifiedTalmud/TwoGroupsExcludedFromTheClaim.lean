import VerifiedTalmud.Catalog
/-! 11b:1–2. The first clause continues the prior marriage case. The second concerns the three listed changes of status. Test these grounds alone. For the second group the edition values one maneh at one hundred dinars. Assume no other charges or credits. -/
namespace Talmud.TwoGroupsExcludedFromTheClaim
open Catalog

def paragraph1 : List String := ["ואין", "להן", "טענת", "בתולים"]
def paragraph2 : List String := ["הגיורת", "והשבויה", "והשפחה", "שנפדו", "ושנתגיירו", "ושנשתחררו", "יתירות", "על", "בנות", "שלש", "שנים", "ויום", "אחד", "כתובתן", "מנה", "ואין", "להן", "טענת", "בתולין:"]

def words : List String := paragraph1 ++ paragraph2
abbrev excluded2058 (prior listed above : Bool) := prior || (listed && above)

theorem textualCase (p l : Bool) :
    ((words.drop 0).take 4 = ["ואין", "להן", "טענת", "בתולים"] ∧
     (words.drop 10).take 7 = ["יתירות", "על", "בנות", "שלש", "שנים", "ויום", "אחד"] ∧
     (words.drop 19).take 4 = ["ואין", "להן", "טענת", "בתולין:"]) ∧
    (excluded2058 p l true ≠ excluded2058 p l false ↔ p = false ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases l <;> decide

theorem consequence (paid balance : Nat) :
    ((words.drop 17).take 6 = ["כתובתן", "מנה", "ואין", "להן", "טענת", "בתולין:"]) ∧
    (paid + balance = 100 → (balance > 0 ↔ paid < 100)) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TwoGroupsExcludedFromTheClaim
