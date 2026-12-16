import VerifiedTalmud.Catalog
/-! 48a:13. The next page completes the phrase with entry into marriage. Assume the ordinary route without a separate handover to messengers. Represent entry by its first effective instant. Authority under this clause lasts strictly until entry. -/
namespace Talmud.UntilEntryUnderTheCanopy
open Catalog

def words : List String := ["מתני׳", "לעולם", "היא", "ברשות", "האב", "עד", "שתכנס"]

abbrev father648 (entry now : Nat) := now < entry

theorem textualCase (betrothal t entry : Nat) :
    ((words.drop 1).take 6 = ["לעולם", "היא", "ברשות", "האב", "עד", "שתכנס"]) ∧
    (betrothal ≤ t → t < entry → father648 entry t) := by
  refine ⟨by decide, ?_⟩
  unfold father648
  omega

theorem consequence (e t : Nat) :
    ((words.drop 1).take 6 = ["לעולם", "היא", "ברשות", "האב", "עד", "שתכנס"]) ∧
    ((father648 e t ∧ ¬ father648 e (t+1)) ↔ e = t+1) := by
  refine ⟨by decide, ?_⟩
  unfold father648
  omega

end Talmud.UntilEntryUnderTheCanopy
