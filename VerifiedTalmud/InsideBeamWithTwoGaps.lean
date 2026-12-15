import VerifiedTalmud.Catalog
/-! 9a:2–4. Use whole handbreadths and the ordinary strict three-handbreadth limit separately at each wall. Zero means contact. A two-handbreadth gap at each end passes the separate tests while their sum exceeds three. Both ends are inside. -/
namespace Talmud.InsideBeamWithTwoGaps
open Catalog

def paragraph2 : List String := ["מאי", "לאו", "משוכה", "מבחוץ", "ותלויה", "מבפנים"]
def paragraph3 : List String := ["לא", "אידי", "ואידי", "מבפנים", "משוכה", "מרוח", "אחת", "ותלויה", "משתי", "רוחות"]
def paragraph4 : List String := ["מהו", "דתימא", "מרוח", "אחת", "אמרינן", "לבוד", "משתי", "רוחות", "לא", "אמרינן", "לבוד", "קמ\"ל"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev attached (both : Bool) (left right : Nat) := left < 3 ∧ right < 3 ∧ (both = true ∨ left = 0 ∨ right = 0)

theorem textualCase (l r : Nat) :
    ((words.drop 6).take 10 = ["לא", "אידי", "ואידי", "מבפנים", "משוכה", "מרוח", "אחת", "ותלויה", "משתי", "רוחות"]) ∧
    ((attached true l r ∧ ¬ attached false l r) ↔ 0 < l ∧ l < 3 ∧ 0 < r ∧ r < 3) := by
  refine ⟨by decide, ?_⟩
  simp [attached] <;> omega

theorem consequence  :
    ((words.drop 18).take 10 = ["מרוח", "אחת", "אמרינן", "לבוד", "משתי", "רוחות", "לא", "אמרינן", "לבוד", "קמ\"ל"]) ∧
    (attached true 2 2 ∧ ¬ attached false 2 2 ∧ 3 < (2 : Nat) + 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.InsideBeamWithTwoGaps
